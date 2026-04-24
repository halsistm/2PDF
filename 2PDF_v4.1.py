"""
NaikouPDF v4.1 - PDF校正チェックツール（最適化版）
赤字ゲラPDF（左）と修正済みPDF（右）を並べて表示し、修正箇所をチェックするツール
"""

import sys
import os
import io
from collections import OrderedDict
import re

import fitz
from PIL import Image, ImageEnhance
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout,
    QHBoxLayout, QPushButton, QLabel, QLineEdit,
    QFileDialog, QMessageBox, QInputDialog, QGraphicsView,
    QGraphicsScene, QGraphicsPixmapItem, QGraphicsRectItem, QGraphicsLineItem,
)
from PySide6.QtCore import Qt, QTimer, QPointF, Signal, QRectF, QEvent
from PySide6.QtGui import (
    QPixmap, QImage, QPainter, QPen, QColor, QFont,
    QWheelEvent, QKeySequence, QAction, QBrush, QPainterPath,
)

try:
    from ocrmac import ocrmac
    OCR_AVAILABLE = True
except ImportError:
    OCR_AVAILABLE = False


# ─────────────────────────────────────────
# LRUキャッシュ（OrderedDictベース）
# ─────────────────────────────────────────
class LRUCache:
    def __init__(self, maxsize=40):
        self._cache = OrderedDict()
        self.maxsize = maxsize

    def __contains__(self, key):
        return key in self._cache

    def __getitem__(self, key):
        self._cache.move_to_end(key)
        return self._cache[key]

    def __setitem__(self, key, value):
        if key in self._cache:
            self._cache.move_to_end(key)
        self._cache[key] = value
        if len(self._cache) > self.maxsize:
            self._cache.popitem(last=False)

    def clear(self):
        self._cache.clear()


# ─────────────────────────────────────────
# スタイル定数
# ─────────────────────────────────────────
_BTN_BASE = """
    QPushButton {
        background-color: rgba(0,0,0,120);
        color: white;
        border: 1px solid rgba(255,255,255,50);
        border-radius: 4px;
        padding: 4px 8px;
        font-weight: bold;
    }
    QPushButton:hover { background-color: rgba(60,60,60,180); }
"""
_BTN_RED   = _BTN_BASE.replace("color: white;", "color: #FF5555;")\
                       .replace("rgba(255,255,255,50)", "rgba(255,85,85,120)")
_BTN_GREEN = _BTN_BASE.replace("color: white;", "color: #55FF55;")\
                       .replace("rgba(255,255,255,50)", "rgba(85,255,85,120)")


# ─────────────────────────────────────────
# カスタム GraphicsView
# ─────────────────────────────────────────
class PDFGraphicsView(QGraphicsView):
    wheel_signal       = Signal(object)
    drop_signal        = Signal(str, str)   # (path, side)
    right_click_signal = Signal(object, str)  # (event, side)

    def __init__(self, side: str, parent=None):
        super().__init__(parent)
        self.side = side
        self.setRenderHints(QPainter.Antialiasing | QPainter.SmoothPixmapTransform)
        self.setOptimizationFlag(QGraphicsView.DontAdjustForAntialiasing, True)
        self.setViewportUpdateMode(QGraphicsView.MinimalViewportUpdate)
        self.setCacheMode(QGraphicsView.CacheBackground)
        self.setTransformationAnchor(QGraphicsView.NoAnchor)
        self.setResizeAnchor(QGraphicsView.NoAnchor)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.setDragMode(QGraphicsView.NoDrag)
        self.setAcceptDrops(True)

    # ドラッグ&ドロップ
    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
            self.setCursor(Qt.DragCopyCursor)
        else:
            event.ignore()

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            event.ignore()

    def dragLeaveEvent(self, event):
        self.setCursor(Qt.ArrowCursor)

    def dropEvent(self, event):
        self.setCursor(Qt.ArrowCursor)
        urls = event.mimeData().urls()
        if urls:
            path = urls[0].toLocalFile()
            if path.lower().endswith(".pdf"):
                self.drop_signal.emit(path, self.side)
                event.acceptProposedAction()
                return
        event.ignore()

    def wheelEvent(self, event: QWheelEvent):
        self.wheel_signal.emit(event)

    def contextMenuEvent(self, event):
        self.right_click_signal.emit(event, self.side)
        event.accept()


# ─────────────────────────────────────────
# メインウィンドウ
# ─────────────────────────────────────────
class NaikouPDF(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("NaikouPDF V4.1")

        # ── PDF ドキュメント ──
        self.doc1: fitz.Document | None = None   # 左：赤字ゲラ
        self.doc2: fitz.Document | None = None   # 右：訂正済み
        self.pdf1_path = ""
        self.pdf2_path = ""
        # pdf2_base_path: 保存ベースとなる注釈なし原本パス。pdf2_path(保存先)とは別管理で重複防止。
        self.pdf2_base_path = ""
        self.current_save_path: str | None = None
        self.is_saved = True

        # ── 表示状態 ──
        self.view_mode        = "continuous"  # "continuous" | "single"
        self.current_page_idx = 0   # 左側（＆連動時の共通）ページ
        self.page_idx_right   = 0   # 右側独立ページ（単ページモード独立時のみ使用）
        self.zoom_left        = 1.2
        self.zoom_right     = 1.2
        self.scroll_x_left  = 0.0
        self.scroll_x_right = 0.0
        self.scroll_y_left  = 0.0
        self.scroll_y_right = 0.0
        self.offset_x       = 0.0
        self.page_margin    = 40

        # ── トリミング ──
        self.auto_trim      = True
        self.trim_threshold = 220
        self.trim_margin    = 30
        self.trim_cache: dict = {}

        # ── キャッシュ ──
        self.cache_left  = LRUCache(maxsize=40)
        self.cache_right = LRUCache(maxsize=40)

        # ── アノテーションデータ ──
        self.ticks_data    = {"left": {}, "right": {}}
        self.comments_data: dict = {}
        self.image_annotations: dict = {}

        # ── OCR ──
        self.dream_rects     = []
        self.last_mouse_pos  = QPointF(0, 0)
        self.ocr_timer       = QTimer(singleShot=True)
        self.ocr_timer.timeout.connect(self._execute_ocr)

        # ── インタラクション ──
        self.mode              = "normal"  # "normal" | "comment" | "image"
        self.active_side       = "left"
        self.mirror_pos        = QPointF(0, 0)
        self.drag_start_pos    = None
        self.pan_start_x       = 0
        self.pan_start_y       = 0
        self.is_dragging       = False
        self.temp_rect_item    = None
        self.captured_image    = None
        self.selected_image    = None  # (page_idx, side, img_idx)
        self.image_drag_offset = None

        # ── ウィンドウサイズ ──
        screen = QApplication.primaryScreen().geometry()
        self.setGeometry(0, 0, screen.width() // 2, screen.height())

        self._setup_ui()
        self._setup_menu()
        self._setup_shortcuts()
        self.installEventFilter(self)

        self.show()
        QTimer.singleShot(200, lambda: self._handle_fit("auto"))

    # ═══════════════════════════════════════
    # UI 構築
    # ═══════════════════════════════════════

    def _setup_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        root = QVBoxLayout(central)
        root.setContentsMargins(0, 0, 0, 0)

        canvas_widget = QWidget()
        canvas_row = QHBoxLayout(canvas_widget)
        canvas_row.setContentsMargins(0, 0, 0, 0)
        canvas_row.setSpacing(12)

        # ── 左ビュー ──
        self.scene_left = QGraphicsScene()
        self.view_left  = PDFGraphicsView("left")
        self.view_left.setScene(self.scene_left)
        self.view_left.setStyleSheet("background-color: #A4A4A4;")
        self.view_left.setMouseTracking(True)
        self.view_left.wheel_signal.connect(lambda e: self._handle_wheel(e, "left"))
        self.view_left.drop_signal.connect(lambda p, _: self._load_pdf_path(p, "left"))
        self.view_left.right_click_signal.connect(
            lambda e, s: self._right_click(e, self.view_left, s))

        # 左オーバーレイ（上端）
        left_ol = QVBoxLayout(self.view_left)
        left_ol.setContentsMargins(10, 10, 10, 10)
        left_ol.setAlignment(Qt.AlignTop | Qt.AlignLeft)

        btn_row_left = QHBoxLayout()
        btn_row_left.setSpacing(8)

        # ページ情報パネル
        page_panel = QWidget()
        page_panel.setStyleSheet("background-color:rgba(0,0,0,120);border-radius:4px;")
        page_panel.setFixedWidth(90)
        pl = QHBoxLayout(page_panel)
        pl.setContentsMargins(5, 0, 5, 0)
        pl.setSpacing(0)

        self.page_entry = QLineEdit("1")
        self.page_entry.setFixedWidth(32)
        self.page_entry.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
        self.page_entry.returnPressed.connect(self._on_page_jump)
        self.page_entry.setStyleSheet(
            "background-color:transparent;color:white;border:none;font-weight:bold;")
        pl.addWidget(self.page_entry)

        self.label_total = QLabel("/ 0")
        self.label_total.setFixedWidth(48)
        self.label_total.setStyleSheet(
            "color:white;font-weight:bold;background:transparent;margin-left:2px;")
        pl.addWidget(self.label_total)
        btn_row_left.addWidget(page_panel)

        self.btn_view_toggle = QPushButton("連続表示")
        self.btn_view_toggle.setStyleSheet(_BTN_BASE)
        self.btn_view_toggle.clicked.connect(self._toggle_view_mode)
        btn_row_left.addWidget(self.btn_view_toggle)

        self.btn_trim = QPushButton("トリム: ON")
        self.btn_trim.setStyleSheet(_BTN_BASE)
        self.btn_trim.clicked.connect(self._toggle_trim)
        btn_row_left.addWidget(self.btn_trim)

        self.label_ocr = QLabel("OCR: -")
        self.label_ocr.setStyleSheet(
            "background-color:rgba(0,0,0,120);color:white;padding:4px 8px;"
            "border-radius:4px;font-weight:bold;")
        btn_row_left.addWidget(self.label_ocr)
        btn_row_left.addStretch()
        left_ol.addLayout(btn_row_left)

        # ── 右ビュー ──
        self.scene_right = QGraphicsScene()
        self.view_right  = PDFGraphicsView("right")
        self.view_right.setScene(self.scene_right)
        self.view_right.setStyleSheet("background-color: #A4A4A4;")
        self.view_right.setMouseTracking(True)
        self.view_right.wheel_signal.connect(lambda e: self._handle_wheel(e, "right"))
        self.view_right.drop_signal.connect(lambda p, _: self._load_pdf_path(p, "right"))
        self.view_right.right_click_signal.connect(
            lambda e, s: self._right_click(e, self.view_right, s))

        # 右オーバーレイ（上端）
        right_ol = QVBoxLayout(self.view_right)
        right_ol.setContentsMargins(10, 10, 10, 10)
        right_ol.setAlignment(Qt.AlignTop | Qt.AlignRight)

        btn_row_right = QHBoxLayout()
        btn_row_right.addStretch()

        self.btn_comment = QPushButton("コメント: OFF")
        self.btn_comment.setStyleSheet(_BTN_BASE)
        self.btn_comment.clicked.connect(self._toggle_comment_mode)
        btn_row_right.addWidget(self.btn_comment)

        self.btn_image = QPushButton("画像貼付: OFF")
        self.btn_image.setStyleSheet(_BTN_BASE)
        self.btn_image.clicked.connect(self._toggle_image_mode)
        btn_row_right.addWidget(self.btn_image)

        self.btn_save = QPushButton("PDF保存")
        self.btn_save.setStyleSheet(_BTN_BASE)
        self.btn_save.clicked.connect(self._save)
        btn_row_right.addWidget(self.btn_save)
        right_ol.addLayout(btn_row_right)

        canvas_row.addWidget(self.view_left, 1)
        canvas_row.addWidget(self.view_right, 1)
        root.addWidget(canvas_widget)

        # イベントフィルタ登録
        self.view_left.viewport().installEventFilter(self)
        self.view_right.viewport().installEventFilter(self)

    # ═══════════════════════════════════════
    # メニュー・ショートカット
    # ═══════════════════════════════════════

    def _setup_menu(self):
        mb = self.menuBar()
        fm = mb.addMenu("ファイル")

        def act(label, slot, shortcut=None):
            a = QAction(label, self)
            if shortcut:
                a.setShortcut(QKeySequence(shortcut))
            a.triggered.connect(slot)
            fm.addAction(a)
            return a

        act("左：赤字PDFを開く",   lambda: self._load_pdf_dialog("left"))
        act("右：訂正済PDFを開く", lambda: self._load_pdf_dialog("right"))
        fm.addSeparator()
        act("上書き保存",          self._save,    "Ctrl+S")
        act("名前を付けて保存...", self._save_as)
        fm.addSeparator()
        act("終了",                self.close)

    def _setup_shortcuts(self):
        def add(keys, slot):
            a = QAction(self)
            if isinstance(keys, list):
                a.setShortcuts([QKeySequence(k) for k in keys])
            else:
                a.setShortcut(QKeySequence(keys))
            a.setShortcutContext(Qt.ApplicationShortcut)
            a.triggered.connect(slot)
            self.addAction(a)

        add(Qt.Key_Left,   lambda: self._change_page(-1))
        add(Qt.Key_Up,     lambda: self._change_page(-1))
        add(Qt.Key_PageUp, lambda: self._change_page(-1))
        add(Qt.Key_Right,  lambda: self._change_page(1))
        add(Qt.Key_Down,   lambda: self._change_page(1))
        add(Qt.Key_PageDown, lambda: self._change_page(1))
        add(Qt.Key_Home,   lambda: self._go_to_page(0))
        add(Qt.Key_End,    lambda: self._go_to_page(-1))

        add(["Ctrl+=", "Ctrl+;", "Ctrl++"], lambda: self._key_zoom(1.1))
        add(["Ctrl+-"],                      lambda: self._key_zoom(0.9))

        for mode, key in [("auto","Ctrl+0"),("100","Ctrl+1"),
                           ("width","Ctrl+2"),("height","Ctrl+3")]:
            add(key, lambda m=mode: self._handle_fit(m))

        add("Ctrl+J", self._focus_page_entry)

    # ═══════════════════════════════════════
    # イベントフィルタ
    # ═══════════════════════════════════════

    def eventFilter(self, obj, event):
        t = event.type()

        # キーボード（Cmd/Ctrl）
        if t == QEvent.KeyPress:
            mod = event.modifiers()
            if mod & (Qt.ControlModifier | Qt.MetaModifier):
                k = event.key()
                if k == Qt.Key_S:
                    self._save(); return True
                if k == Qt.Key_J:
                    self._focus_page_entry(); return True
                fit_map = {Qt.Key_0:"auto", Qt.Key_1:"100",
                           Qt.Key_2:"width", Qt.Key_3:"height"}
                if k in fit_map:
                    self._handle_fit(fit_map[k]); return True
                if k in (Qt.Key_Plus, Qt.Key_Semicolon, Qt.Key_Equal):
                    self._key_zoom(1.1); return True
                if k in (Qt.Key_Minus, 45):
                    self._key_zoom(0.9); return True

        # マウスイベント
        is_left_vp = (obj == self.view_left.viewport())
        is_right_vp = (obj == self.view_right.viewport())
        if not (is_left_vp or is_right_vp):
            return super().eventFilter(obj, event)

        view = self.view_left if is_left_vp else self.view_right
        side = "left"         if is_left_vp else "right"

        if t == QEvent.MouseButtonPress and event.button() == Qt.LeftButton:
            self._on_press(event, view, side)
            return True
        if t == QEvent.MouseMove:
            self._on_move(event, view, side)
            return True
        if t == QEvent.MouseButtonRelease:
            self._on_release(event, view, side)
            return True

        return super().eventFilter(obj, event)

    # ═══════════════════════════════════════
    # PDF 読み込み
    # ═══════════════════════════════════════

    def _load_pdf_dialog(self, side):
        label = "赤字ゲラ" if side == "left" else "訂正済み"
        path, _ = QFileDialog.getOpenFileName(
            self, f"{label}PDFを選択", "", "PDF Files (*.pdf)")
        if path:
            self._load_pdf_path(path, side)

    def _load_pdf_path(self, path: str, side: str):
        if side == "left":
            self.pdf1_path = path
            self.doc1 = fitz.open(path)
            self.cache_left.clear()
            self.trim_cache.clear()
            self.current_page_idx = 0
            self.label_total.setText(f"/ {len(self.doc1)}")
        else:
            self.pdf2_path = path
            self.pdf2_base_path = path   # まず原本パスとして記録（_restore_annotationsで上書きされる場合あり）
            self.doc2 = fitz.open(path)
            self.cache_right.clear()
            self.comments_data = {}
            self.image_annotations = {}
            self.current_save_path = None
            self.page_idx_right = 0
            self._restore_annotations()

        # レイアウト確定後にスクロール位置を再計算
        QApplication.processEvents()
        self.scroll_x_left = 0.0
        self.scroll_x_right = 0.0
        if self.doc1:
            self.scroll_x_left = self._centered_scroll(
                self.doc1, self.zoom_left, self.current_page_idx, "left",
                self.view_left.width())
        if self.doc2:
            p = min(self.current_page_idx, len(self.doc2) - 1)
            self.scroll_x_right = self._centered_scroll(
                self.doc2, self.zoom_right, p, "right",
                self.view_right.width())

        self.is_saved = True
        self.raise_()
        self.activateWindow()
        self._render()

    def _restore_annotations(self):
        """保存済みPDFから注釈データを復元し、元PDFのベースパスも復元する"""
        if not self.doc2:
            return
        # NaikouPDF_Annotatedファイルを開いた場合、元PDFパスをメタデータから復元
        meta = self.doc2.metadata
        if meta.get("producer", "") == "NaikouPDF_Annotated":
            stored_base = meta.get("keywords", "")
            if stored_base and os.path.exists(stored_base):
                self.pdf2_base_path = stored_base
            # base が見つからない場合は _load_pdf_path でセットされた pdf2_path のまま
        for page_idx in range(len(self.doc2)):
            page = self.doc2[page_idx]
            for annot in page.annots():
                title = annot.info.get("title", "")
                key = (page_idx, "right")

                if title in ("指示", "指示エリア"):
                    self.comments_data.setdefault(key, []).append({
                        "rect": annot.rect,
                        "text": annot.info.get("content", ""),
                        "title": "指示",
                    })

                elif title == "画像貼付":
                    target_rect = annot.rect
                    image_data = None
                    for img in page.get_images(full=True):
                        rects = page.get_image_rects(img[0])
                        if rects and any(
                            r.intersect(target_rect).get_area() > 0 for r in rects
                        ):
                            pix = fitz.Pixmap(self.doc2, img[0])
                            image_data = pix.tobytes("png")
                            break
                    if image_data:
                        self.image_annotations.setdefault(key, []).append({
                            "rect": target_rect,
                            "image_data": image_data,
                            "title": "画像貼付",
                        })

    # ═══════════════════════════════════════
    # 表示モード・トリム切替
    # ═══════════════════════════════════════

    def _toggle_view_mode(self):
        if self.view_mode == "continuous":
            self.view_mode = "single"
            self.btn_view_toggle.setText("単ページ表示")
            self.scroll_x_left = self.scroll_x_right = 0.0
            self.scroll_y_left = self.scroll_y_right = 0.0
            # 連続→単ページ切替時は右側を左と同じページに合わせる
            if self.doc2:
                self.page_idx_right = min(self.current_page_idx, len(self.doc2) - 1)
        else:
            self.view_mode = "continuous"
            self.btn_view_toggle.setText("連続表示")
            self._on_page_jump()
        self._render()

    def _toggle_trim(self):
        self.auto_trim = not self.auto_trim
        self.trim_cache.clear()
        self.cache_left.clear()
        self.btn_trim.setText(f"トリム: {'ON' if self.auto_trim else 'OFF'}")
        self._render()

    def _toggle_comment_mode(self):
        if self.mode == "comment":
            self.mode = "normal"
            self.btn_comment.setText("コメント: OFF")
            self.btn_comment.setStyleSheet(_BTN_BASE)
        else:
            self.mode = "comment"
            self.btn_comment.setText("コメント: ON")
            self.btn_comment.setStyleSheet(_BTN_RED)
        self._render()

    def _toggle_image_mode(self):
        if self.mode == "image":
            self.mode = "normal"
            self.btn_image.setText("画像貼付: OFF")
            self.btn_image.setStyleSheet(_BTN_BASE)
            self.captured_image = None
            self._clear_drag_state()
        else:
            self.mode = "image"
            self.btn_image.setText("画像貼付: ON")
            self.btn_image.setStyleSheet(_BTN_GREEN)
            self.captured_image = None
            self._clear_drag_state()
        self._render()

    def _clear_drag_state(self):
        self.drag_start_pos = None
        self.is_dragging = False
        if self.temp_rect_item:
            sc = self.temp_rect_item.scene()
            if sc:
                sc.removeItem(self.temp_rect_item)
            self.temp_rect_item = None

    # ═══════════════════════════════════════
    # ページ操作
    # ═══════════════════════════════════════

    def _change_page(self, delta: int):
        if not self.doc1:
            return
        new = self.current_page_idx + delta
        if 0 <= new < len(self.doc1):
            self.current_page_idx = new
            self.page_entry.setText(str(new + 1))
            if self.view_mode == "continuous":
                self._on_page_jump()
            else:
                # 単ページモード：右側も連動して送る
                if self.doc2:
                    self.page_idx_right = min(new, len(self.doc2) - 1)
                self._render()

    def _go_to_page(self, idx: int):
        if not self.doc1:
            return
        target = idx if idx >= 0 else len(self.doc1) - 1
        self.current_page_idx = max(0, min(target, len(self.doc1) - 1))
        self.page_entry.setText(str(self.current_page_idx + 1))
        if self.view_mode == "continuous":
            self._on_page_jump()
        else:
            self._render()

    def _on_page_jump(self):
        if not self.doc1:
            return
        try:
            target = int(self.page_entry.text()) - 1
        except ValueError:
            return
        self.current_page_idx = max(0, min(target, len(self.doc1) - 1))
        if self.view_mode == "continuous":
            self.scroll_x_left = self._scroll_for_index(
                self.doc1, self.zoom_left, self.current_page_idx, "left")
            if self.doc2:
                r = min(self.current_page_idx, len(self.doc2) - 1)
                self.scroll_x_right = self._scroll_for_index(
                    self.doc2, self.zoom_right, r, "right")
            self.offset_x = self.scroll_x_right - self.scroll_x_left
        self._render()

    def _focus_page_entry(self):
        self.page_entry.setFocus()
        self.page_entry.selectAll()

    # ═══════════════════════════════════════
    # ズーム・フィット
    # ═══════════════════════════════════════

    def _handle_wheel(self, event: QWheelEvent, side: str):
        if self.view_mode == "single":
            delta = -1 if event.angleDelta().y() > 0 else 1
            mod = QApplication.keyboardModifiers()
            independent = bool(mod & (Qt.ControlModifier | Qt.MetaModifier))
            if independent:
                # Cmd+ホイール：カーソルがあるウインドウのみページ送り
                if side == "left":
                    self._change_page_left(delta)
                else:
                    self._change_page_right(delta)
            else:
                # 通常ホイール：左右連動
                self._change_page(delta)
        else:
            factor = 1.05 if event.angleDelta().y() > 0 else 0.95
            self._zoom_by(factor, side, event.position())

    def _change_page_left(self, delta: int):
        """左側のみページ送り（単ページ独立モード用）"""
        if not self.doc1:
            return
        new = self.current_page_idx + delta
        if 0 <= new < len(self.doc1):
            self.current_page_idx = new
            self.page_entry.setText(str(new + 1))
            self._render()

    def _change_page_right(self, delta: int):
        """右側のみページ送り（単ページ独立モード用）"""
        if not self.doc2:
            return
        new = self.page_idx_right + delta
        if 0 <= new < len(self.doc2):
            self.page_idx_right = new
            self._render()


    def _key_zoom(self, factor: float):
        self._zoom_by(factor, self.active_side)

    def _zoom_by(self, factor: float, side: str, cursor_vp=None):
        """
        zoom-to-cursor 実装。
        cursor_vp: ビューポート座標 (QPointF)。None なら画面中央基準。

        連続モードのページ配置：
          page i の scene_x = ax + scroll_x - zoom*W_i - i*page_margin
        zoom を f 倍すると zoom*W_i は f 倍されるが page_margin は固定ピクセルのまま。
        そのため通常の scroll' = f*scroll + (1-f)*(sx-ax) に加えて
          + (1-f) * i * page_margin
        の補正が必要。i = カーソル下のページ番号。
        """
        view = self.view_left if side == "left" else self.view_right
        mapped = view.mapToScene(view.viewport().rect()).boundingRect()
        ax = mapped.center().x()
        ay = mapped.center().y()

        if cursor_vp is not None:
            from PySide6.QtCore import QPoint
            sp = view.mapToScene(QPoint(int(cursor_vp.x()), int(cursor_vp.y())))
            sx, sy = sp.x(), sp.y()

            # 連続モード：カーソル下のページ番号を取得して page_margin 累積誤差を補正
            if self.view_mode == "continuous":
                page_i, _, _ = self._canvas_to_pdf(cursor_vp, view, side)
                i = page_i if page_i is not None else 0
            else:
                i = 0
        else:
            sx, sy = ax, ay
            i = 0

        f = factor
        # page_margin は zoom 非依存の固定ピクセルなので補正が必要
        margin_corr = (1 - f) * i * self.page_margin

        if side == "left":
            self.zoom_left *= f
            self.scroll_x_left  = f * self.scroll_x_left  + (1 - f) * (sx - ax) + margin_corr
            self.scroll_y_left  = f * self.scroll_y_left  + (1 - f) * (sy - ay)
            self.cache_left.clear()
        else:
            if not self.doc2:
                return
            self.zoom_right *= f
            self.scroll_x_right = f * self.scroll_x_right + (1 - f) * (sx - ax) + margin_corr
            self.scroll_y_right = f * self.scroll_y_right + (1 - f) * (sy - ay)
            self.cache_right.clear()
        self._render()

    def _handle_fit(self, mode="auto"):
        if not self.doc1:
            return
        # 連続モード：現在ページ推定
        if self.view_mode == "continuous":
            vw = self.view_left.width()
            cx = vw * 0.5 + self.scroll_x_left
            self.current_page_idx = self._estimate_page_at_x(
                self.doc1, self.zoom_left, cx, "left")
        self._fit_to_window(mode)
        self._render()

    def _fit_to_window(self, mode="auto"):
        # レイアウト未確定ガード
        if self.view_left.width() > self.width() * 0.8:
            QTimer.singleShot(50, lambda: self._fit_to_window(mode))
            return

        vw_l = self.view_left.mapToScene(self.view_left.viewport().rect()).boundingRect().width()
        vh_l = self.view_left.height()
        vw_r = self.view_right.mapToScene(self.view_right.viewport().rect()).boundingRect().width()
        vh_r = self.view_right.height()
        if vw_l < 10 or vh_l < 10:
            return

        if self.doc1:
            rect = self._trimmed_rect(self.current_page_idx)
            if mode == "100":    self.zoom_left = 1.0
            elif mode == "width":  self.zoom_left = vw_l / rect.width
            elif mode == "height": self.zoom_left = vh_l / rect.height
            else:                  self.zoom_left = min(vw_l / rect.width, vh_l / rect.height) * 0.98
            self.cache_left.clear()

        if self.doc2:
            p = min(self.current_page_idx, len(self.doc2) - 1)
            rect2 = self.doc2[p].rect
            if mode == "100":    self.zoom_right = 1.0
            elif mode == "width":  self.zoom_right = vw_r / rect2.width
            elif mode == "height": self.zoom_right = vh_r / rect2.height
            else:                  self.zoom_right = min(vw_r / rect2.width, vh_r / rect2.height) * 0.98
            self.cache_right.clear()

        if self.view_mode == "continuous":
            if self.doc1:
                self.scroll_x_left = self._centered_scroll(
                    self.doc1, self.zoom_left, self.current_page_idx, "left", vw_l)
            if self.doc2:
                r = min(self.current_page_idx, len(self.doc2) - 1)
                self.scroll_x_right = self._centered_scroll(
                    self.doc2, self.zoom_right, r, "right", vw_r)
            self.offset_x = self.scroll_x_right - self.scroll_x_left
        else:
            self.scroll_x_left = self.scroll_x_right = 0.0
            self.scroll_y_left = self.scroll_y_right = 0.0

        self.page_entry.setText(str(self.current_page_idx + 1))

    # ── スクロール計算 ────────────────────

    def _centered_scroll(self, doc, zoom, idx, side, view_width) -> float:
        total = 0.0
        for i in range(idx):
            rect = self._trimmed_rect(i) if side == "left" else doc[i].rect
            total += rect.width * zoom + self.page_margin
        rect = self._trimmed_rect(idx) if side == "left" else doc[idx].rect
        return total + rect.width * zoom / 2.0

    def _scroll_for_index(self, doc, zoom, idx, side) -> float:
        total = 0.0
        for i in range(idx):
            rect = self._trimmed_rect(i) if side == "left" else doc[i].rect
            total += rect.width * zoom + self.page_margin
        return total

    def _estimate_page_at_x(self, doc, zoom, x_val, side) -> int:
        acc = 0.0
        for i in range(len(doc)):
            rect = self._trimmed_rect(i) if side == "left" else doc[i].rect
            pw = rect.width * zoom + self.page_margin
            if acc <= x_val < acc + pw:
                return i
            acc += pw
        return max(0, min(len(doc) - 1, self.current_page_idx))

    # ── トリムキャッシュ ─────────────────

    def _trimmed_rect(self, page_idx: int) -> fitz.Rect:
        if not self.auto_trim or not self.doc1:
            return self.doc1[page_idx].rect if self.doc1 else fitz.Rect(0, 0, 1, 1)
        if page_idx in self.trim_cache:
            return self.trim_cache[page_idx]
        page = self.doc1[page_idx]
        pix = page.get_pixmap(matrix=fitz.Matrix(0.5, 0.5))
        img = Image.frombytes("RGB", [pix.width, pix.height], pix.samples).convert("L")
        inv = img.point(lambda p: 255 if p < self.trim_threshold else 0)
        bbox = inv.getbbox()
        if not bbox:
            return page.rect
        m = self.trim_margin
        result = fitz.Rect(
            max(0, bbox[0] * 2 - m), max(0, bbox[1] * 2 - m),
            min(page.rect.width, bbox[2] * 2 + m),
            min(page.rect.height, bbox[3] * 2 + m),
        )
        self.trim_cache[page_idx] = result
        return result

    # ═══════════════════════════════════════
    # 描画
    # ═══════════════════════════════════════

    def _render(self):
        # ページ表示更新
        if self.doc1:
            if not self.page_entry.hasFocus():
                self.page_entry.setText(str(self.current_page_idx + 1))
            self.label_total.setText(f"/ {len(self.doc1)}")

        # temp_rect_item 保護
        saved = self._save_temp_rect()
        self.scene_left.clear()
        self.scene_right.clear()

        # スクロール位置が 0 なら再計算（初期描画用）
        if self.doc1 and self.scroll_x_left == 0 and self.view_mode == "continuous":
            vw = self.view_left.width()
            if vw > 10:
                self.scroll_x_left = self._centered_scroll(
                    self.doc1, self.zoom_left, self.current_page_idx, "left", vw)
        if self.doc2 and self.scroll_x_right == 0 and self.view_mode == "continuous":
            vw = self.view_right.width()
            if vw > 10:
                p = min(self.current_page_idx, len(self.doc2) - 1)
                self.scroll_x_right = self._centered_scroll(
                    self.doc2, self.zoom_right, p, "right", vw)

        if self.doc1:
            self._draw_side(self.scene_left,  self.view_left,
                            self.doc1, self.scroll_x_left,  self.scroll_y_left,
                            self.zoom_left,  self.cache_left,  "left")
        else:
            self._draw_empty(self.scene_left, self.view_left,
                             "← 左：赤字ゲラPDFをドロップ\n(またはファイルメニューから選択)")

        if self.doc2:
            self._draw_side(self.scene_right, self.view_right,
                            self.doc2, self.scroll_x_right, self.scroll_y_right,
                            self.zoom_right, self.cache_right, "right")
        else:
            self._draw_empty(self.scene_right, self.view_right,
                             "右：訂正済PDFをドロップ →\n(またはファイルメニューから選択)")

        if self.doc1 or self.doc2:
            self._draw_mirror_cursor()

        self._restore_temp_rect(saved)

    def _draw_empty(self, scene, view, text):
        item = scene.addText(text)
        item.setDefaultTextColor(QColor("white"))
        item.setFont(QFont("Arial", 14))
        item.setPos(view.width() / 2 - 150, 300)

    def _draw_side(self, scene, view, doc, scroll_x, scroll_y, zoom, cache, side):
        vw, vh = view.width(), view.height()
        if vw < 10 or vh < 10 or not doc:
            return

        if self.view_mode == "single":
            # 単ページモード：左右独立ページ対応
            page_idx = self.current_page_idx if side == "left" else self.page_idx_right
            pages = [page_idx] if page_idx < len(doc) else []
            current_pos_x = 0.0
        else:
            pages = range(len(doc))
            mapped = view.mapToScene(view.viewport().rect()).boundingRect()
            current_pos_x = mapped.x() + mapped.width() / 2 + scroll_x
        for i in pages:
            rect = self._trimmed_rect(i) if side == "left" else doc[i].rect
            pw = rect.width  * zoom
            ph = rect.height * zoom

            # 配置座標
            if self.view_mode == "single":
                mapped = view.mapToScene(view.viewport().rect()).boundingRect()
                x_tl = mapped.center().x() - pw / 2 + scroll_x
                y_tl = mapped.center().y() - ph / 2 + scroll_y
            else:
                x_tl = current_pos_x - pw
                # ─ scene座標で y_tl を計算（_canvas_to_pdf と完全一致） ─
                y_tl = mapped.y() + vh / 2 - ph / 2 + scroll_y

            # 画面外スキップ
            margin = self.page_margin * 10
            if x_tl > vw + margin or x_tl + pw < -margin:
                if self.view_mode == "continuous":
                    current_pos_x -= pw + self.page_margin
                continue

            # ── レンダリング（キャッシュ利用）──
            cache_key = (i, zoom)
            if cache_key not in cache:
                render_zoom = zoom * 1.5 if zoom < 2.0 else zoom
                pix = doc[i].get_pixmap(
                    matrix=fitz.Matrix(render_zoom, render_zoom),
                    clip=rect, alpha=False, annots=True)
                img = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
                img = img.resize((int(pw), int(ph)), Image.LANCZOS)
                raw = img.tobytes("raw", "RGB")
                qimg = QImage(raw, img.width, img.height, 3 * img.width, QImage.Format_RGB888)
                cache[cache_key] = QPixmap.fromImage(qimg)

            pixmap = cache[cache_key]
            actual_pw = pixmap.width()
            actual_ph = pixmap.height()

            if self.view_mode == "continuous":
                x_tl = current_pos_x - actual_pw
                # ─ scene 座標（_canvas_to_pdf と完全一致） ─
                y_tl = mapped.y() + vh / 2 - actual_ph / 2 + scroll_y

            pix_item = scene.addPixmap(pixmap)
            pix_item.setPos(x_tl, y_tl)

            # ── OCRハイライト ──
            if side == "right" and self.dream_rects:
                for d_idx, d_rect in self.dream_rects:
                    if d_idx == i:
                        hx0 = x_tl + (d_rect.x0 - rect.x0) * zoom
                        hy0 = y_tl + (d_rect.y0 - rect.y0) * zoom
                        hx1 = x_tl + (d_rect.x1 - rect.x0) * zoom
                        hy1 = y_tl + (d_rect.y1 - rect.y0) * zoom
                        q_rect = QRectF(hx0 - 6, hy0 - 23, hx1 - hx0 + 12, hy1 - hy0 + 7)
                        path = QPainterPath()
                        path.addRoundedRect(q_rect, 4.0, 4.0)
                        hi = scene.addPath(path)
                        hi.setBrush(QBrush(QColor(255, 105, 180, 80)))
                        hi.setPen(QPen(QColor(255, 105, 180, 150), 1))
                        hi.setZValue(1.0)

            # ── チェックマーク ──
            if i in self.ticks_data[side]:
                ck_pen = QPen(QColor(0, 120, 215), 8, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin)
                for px_t, py_t in self.ticks_data[side][i]:
                    tx = x_tl + (px_t - rect.x0) * zoom
                    ty = y_tl + (py_t - rect.y0) * zoom
                    l1 = QGraphicsLineItem(tx - 20, ty,      tx - 6, ty + 16)
                    l2 = QGraphicsLineItem(tx - 6,  ty + 16, tx + 24, ty - 20)
                    for l in (l1, l2):
                        l.setPen(ck_pen)
                        scene.addItem(l)

            key = (i, side)

            # ── コメント ──
            if key in self.comments_data:
                for c in self.comments_data[key]:
                    r = c["rect"]
                    cx0 = x_tl + (r.x0 - rect.x0) * zoom
                    cy0 = y_tl + (r.y0 - rect.y0) * zoom
                    cx1 = x_tl + (r.x1 - rect.x0) * zoom
                    cy1 = y_tl + (r.y1 - rect.y0) * zoom
                    crect = QGraphicsRectItem(cx0, cy0, cx1 - cx0, cy1 - cy0)
                    crect.setBrush(QBrush(QColor("yellow"), Qt.Dense4Pattern))
                    crect.setPen(QPen(QColor("orange")))
                    scene.addItem(crect)

            # ── 画像アノテーション（1箇所のみ） ──
            if key in self.image_annotations:
                for img_idx, img_data in enumerate(self.image_annotations[key]):
                    img_rect = img_data["rect"]
                    ix0 = x_tl + (img_rect.x0 - rect.x0) * zoom
                    iy0 = y_tl + (img_rect.y0 - rect.y0) * zoom
                    iw  = (img_rect.x1 - img_rect.x0) * zoom
                    ih  = (img_rect.y1 - img_rect.y0) * zoom

                    # PIL → QPixmap
                    pil_img = Image.open(io.BytesIO(img_data["image_data"]))
                    pil_img = pil_img.resize((max(1, int(iw)), max(1, int(ih))), Image.LANCZOS)
                    mode_str = "RGBA" if pil_img.mode == "RGBA" else "RGB"
                    pil_img = pil_img.convert(mode_str)
                    bpp = 4 if mode_str == "RGBA" else 3
                    fmt = QImage.Format_RGBA8888 if mode_str == "RGBA" else QImage.Format_RGB888
                    raw = pil_img.tobytes("raw", mode_str)
                    qimg2 = QImage(raw, pil_img.width, pil_img.height, bpp * pil_img.width, fmt)
                    qpix = QPixmap.fromImage(qimg2)
                    img_item = QGraphicsPixmapItem(qpix)
                    img_item.setPos(ix0, iy0)
                    scene.addItem(img_item)

                    # 選択中はシアン枠、それ以外は赤枠
                    is_sel = (self.selected_image is not None
                              and self.selected_image == (i, side, img_idx))
                    color = QColor("#00FFFF") if is_sel else QColor("#FF0000")
                    width = 4 if is_sel else 3
                    border = QGraphicsRectItem(ix0, iy0, iw, ih)
                    border.setPen(QPen(color, width, Qt.SolidLine))
                    border.setBrush(QBrush(Qt.NoBrush))
                    scene.addItem(border)

            if self.view_mode == "continuous":
                current_pos_x -= actual_pw + self.page_margin

        # ── センターガイド線（連続モード） ──
        if self.view_mode == "continuous":
            mapped = view.mapToScene(view.viewport().rect()).boundingRect()
            cx = mapped.x() + mapped.width() / 2
            pen = QPen(QColor(3, 200, 70, 80), 4, Qt.DashLine)
            pen.setDashPattern([3, 4])
            pen.setCapStyle(Qt.RoundCap)
            line = scene.addLine(cx, mapped.top(), cx, mapped.bottom(), pen)
            line.setZValue(1.2)

    def _draw_mirror_cursor(self):
        """アクティブでない側にミラーカーソルを表示"""
        target_scene = self.scene_right if self.active_side == "left" else self.scene_left
        target_view  = self.view_right  if self.active_side == "left" else self.view_left

        # mirror_pos はソース側のビューポート座標。
        # 両ビューは同じサイズなので、そのビューポート座標をターゲット側のシーン座標に変換する。
        from PySide6.QtCore import QPoint
        vp_pt = QPoint(int(self.mirror_pos.x()), int(self.mirror_pos.y()))
        scene_pt = target_view.mapToScene(vp_pt)
        mx, my = scene_pt.x(), scene_pt.y()

        # ターゲットビューの可視シーン領域（線の端点に使う）
        mapped = target_view.mapToScene(target_view.viewport().rect()).boundingRect()

        pen = QPen(QColor(40, 200, 200, 100), 2, Qt.DashLine)
        pen.setDashPattern([2, 2])
        lv = target_scene.addLine(mx, mapped.top(), mx, mapped.bottom(), pen)
        lh = target_scene.addLine(mapped.left(), my, mapped.right(), my, pen)
        lv.setZValue(1.5)
        lh.setZValue(1.5)

        ellipse = target_scene.addEllipse(mx - 10, my - 10, 20, 20,
                                          QPen(QColor("#A6FFDC"), 0))
        ellipse.setBrush(QBrush(QColor(0, 255, 255, 100)))
        ellipse.setZValue(2.0)

    # ── temp_rect_item の保護・復元 ────────

    def _save_temp_rect(self):
        if not self.temp_rect_item:
            return None
        sc = self.temp_rect_item.scene()
        return {
            "side": "left" if sc == self.scene_left else "right",
            "rect": self.temp_rect_item.rect(),
            "pen":  self.temp_rect_item.pen(),
            "brush": self.temp_rect_item.brush(),
        }

    def _restore_temp_rect(self, saved):
        if not saved:
            return
        self.temp_rect_item = QGraphicsRectItem()
        self.temp_rect_item.setRect(saved["rect"])
        self.temp_rect_item.setPen(saved["pen"])
        self.temp_rect_item.setBrush(saved["brush"])
        sc = self.scene_left if saved["side"] == "left" else self.scene_right
        sc.addItem(self.temp_rect_item)

    # ═══════════════════════════════════════
    # マウスイベント処理
    # ═══════════════════════════════════════

    def _on_press(self, event, view, side):
        pos = event.pos()

        # 画像選択（normalモード、右側）
        if self.mode == "normal" and side == "right" and self.doc2:
            idx, px, py = self._canvas_to_pdf(pos, view, side)
            if idx is not None:
                key = (idx, side)
                for img_idx, img_data in enumerate(self.image_annotations.get(key, [])):
                    r = img_data["rect"]
                    if r.x0 <= px <= r.x1 and r.y0 <= py <= r.y1:
                        self.selected_image    = (idx, side, img_idx)
                        self.image_drag_offset = QPointF(px - r.x0, py - r.y0)
                        self.drag_start_pos    = pos
                        self.is_dragging       = False
                        return

        # コメントモードは右側のみ
        if self.mode == "comment" and side != "right":
            return

        self.drag_start_pos = pos
        self.pan_start_x    = pos.x()
        self.pan_start_y    = pos.y()
        self.is_dragging    = False

        if self.mode == "comment" and side == "right":
            self.temp_rect_item = QGraphicsRectItem()
            self.temp_rect_item.setPen(QPen(QColor("yellow"), 2, Qt.DashLine))
            self.scene_right.addItem(self.temp_rect_item)

        elif self.mode == "image" and side == "left":
            self.temp_rect_item = QGraphicsRectItem()
            self.temp_rect_item.setPen(QPen(QColor("#55FF55"), 3, Qt.DashLine))
            self.temp_rect_item.setBrush(QBrush(QColor(85, 255, 85, 30)))
            self.scene_left.addItem(self.temp_rect_item)

        elif self.mode == "normal":
            idx, _, _ = self._canvas_to_pdf(pos, view, side)
            if idx is not None:
                self.page_entry.setText(str(idx + 1))

    def _on_move(self, event, view, side):
        pos = event.pos()

        if self.drag_start_pos is not None:
            self.is_dragging = True

            # 画像移動
            if self.selected_image and side == "right":
                view.setCursor(Qt.ClosedHandCursor)
                idx, px, py = self._canvas_to_pdf(pos, view, side)
                if idx is not None and idx == self.selected_image[0]:
                    p_idx, img_side, img_idx = self.selected_image
                    key = (p_idx, img_side)
                    if key in self.image_annotations:
                        img_data = self.image_annotations[key][img_idx]
                        r = img_data["rect"]
                        page_rect = self.doc2[idx].rect
                        w = r.x1 - r.x0
                        h = r.y1 - r.y0
                        nx = max(page_rect.x0, min(px - self.image_drag_offset.x(),
                                                    page_rect.x1 - w))
                        ny = max(page_rect.y0, min(py - self.image_drag_offset.y(),
                                                    page_rect.y1 - h))
                        img_data["rect"] = fitz.Rect(nx, ny, nx + w, ny + h)
                        self.is_saved = False
                        self._render()
                return

            # コメント矩形ドラッグ
            if self.mode == "comment" and self.temp_rect_item and side == "right":
                view.setCursor(Qt.CrossCursor)
                start_sc = view.mapToScene(self.drag_start_pos)
                curr_sc  = view.mapToScene(pos)
                self.temp_rect_item.setRect(QRectF(start_sc, curr_sc).normalized())
                return

            # 画像キャプチャ矩形ドラッグ
            if self.mode == "image" and self.temp_rect_item and side == "left":
                view.setCursor(Qt.CrossCursor)
                start_sc = view.mapToScene(self.drag_start_pos)
                curr_sc  = view.mapToScene(pos)
                self.temp_rect_item.setRect(QRectF(start_sc, curr_sc).normalized())
                return

            # パン（スクロール）
            if self.mode == "normal":
                dx = pos.x() - self.pan_start_x
                dy = pos.y() - self.pan_start_y
                mod = QApplication.keyboardModifiers()
                independent = bool(mod & (Qt.ControlModifier | Qt.MetaModifier))

                if independent:
                    if side == "left":
                        self.scroll_x_left  += dx
                        self.scroll_y_left  += dy
                    else:
                        if self.doc2:
                            self.scroll_x_right += dx
                            self.scroll_y_right += dy
                else:
                    self.scroll_x_left  += dx
                    self.scroll_y_left  += dy
                    if self.doc2:
                        self.scroll_x_right += dx
                        self.scroll_y_right += dy

                if self.doc2:
                    self.offset_x = self.scroll_x_right - self.scroll_x_left

                self.pan_start_x = pos.x()
                self.pan_start_y = pos.y()

                if self.view_mode == "continuous" and self.doc1:
                    cx = self.view_left.width() * 0.5 + self.scroll_x_left
                    self.current_page_idx = self._estimate_page_at_x(
                        self.doc1, self.zoom_left, cx, "left")

                self._render()
                return

        else:
            # ドラッグなし：カーソル & ミラー更新
            if self.mode == "normal" and side == "right":
                idx, px, py = self._canvas_to_pdf(pos, view, side)
                if idx is not None:
                    for img_data in self.image_annotations.get((idx, side), []):
                        r = img_data["rect"]
                        if r.x0 <= px <= r.x1 and r.y0 <= py <= r.y1:
                            view.setCursor(Qt.OpenHandCursor)
                            self.mirror_pos = pos
                            self.active_side = side
                            self._render()
                            return

            if self.mode == "comment" and side == "right":
                view.setCursor(Qt.CrossCursor)
            elif self.mode == "image" and side == "left":
                view.setCursor(Qt.CrossCursor)
            elif self.mode == "image" and side == "right" and self.captured_image:
                view.setCursor(Qt.PointingHandCursor)
            else:
                view.setCursor(Qt.ArrowCursor)

            self.mirror_pos  = pos
            self.active_side = side

            # OCRタイマー（左側のみ）
            if side == "left" and self.doc1 and self.doc2 and OCR_AVAILABLE:
                self.last_mouse_pos = pos
                self.ocr_timer.stop()
                self.ocr_timer.start(50)

            self._render()

    def _on_release(self, event, view, side):
        if self.drag_start_pos is None:
            return
        pos  = event.pos()
        dist = (pos - self.drag_start_pos).manhattanLength()

        # 画像移動完了
        if self.selected_image and self.is_dragging:
            view.setCursor(Qt.ArrowCursor)
            self.selected_image    = None
            self.image_drag_offset = None
            self.drag_start_pos    = None
            self.is_dragging       = False
            self._render()
            return

        if self.mode == "comment" and side == "right" and self.is_dragging and dist > 5:
            view.setCursor(Qt.ArrowCursor)
            # drag_start_pos / event.pos() はビューポート座標なので
            # scene 座標に変換してから _add_comment へ渡す
            start_sc = view.mapToScene(self.drag_start_pos)
            end_sc   = view.mapToScene(pos)
            self._add_comment(start_sc, end_sc)
            # ダイアログ内で temp_rect_item を削除するので return
            return

        elif self.mode == "image":
            if side == "left" and self.is_dragging and dist > 15:
                view.setCursor(Qt.ArrowCursor)
                start_sc = view.mapToScene(self.drag_start_pos)
                end_sc   = view.mapToScene(pos)
                self._capture_image(start_sc, end_sc)
            elif side == "right" and not self.is_dragging and self.captured_image:
                view.setCursor(Qt.ArrowCursor)
                self._paste_image(pos)

        elif self.mode == "normal" and dist <= 5:
            self._add_tick(pos, view, side)

        # temp_rect_item を正しいシーンから削除
        self._clear_drag_state()
        self.selected_image = None

        # カーソル再設定
        if self.mode == "comment" and side == "right":
            view.setCursor(Qt.CrossCursor)
        elif self.mode == "image" and side == "left":
            view.setCursor(Qt.CrossCursor)
        elif self.mode == "image" and side == "right" and self.captured_image:
            view.setCursor(Qt.PointingHandCursor)
        else:
            view.setCursor(Qt.ArrowCursor)

        self._render()

    def _right_click(self, event, view, side):
        """右クリックで印・コメント・画像を削除"""
        self._clear_drag_state()
        pos = event.pos()
        doc = self.doc1 if side == "left" else self.doc2
        if not doc:
            return
        idx, px, py = self._canvas_to_pdf(pos, view, side)
        if idx is None:
            return

        # チェック印の削除
        if idx in self.ticks_data[side]:
            zoom = self.zoom_left if side == "left" else self.zoom_right
            thresh = 25 / zoom
            before = len(self.ticks_data[side][idx])
            self.ticks_data[side][idx] = [
                t for t in self.ticks_data[side][idx]
                if ((t[0] - px) ** 2 + (t[1] - py) ** 2) ** 0.5 > thresh
            ]
            if len(self.ticks_data[side][idx]) < before:
                self._render()
                return

        key = (idx, side)

        # 画像アノテーションの削除
        for j, img_data in enumerate(self.image_annotations.get(key, [])):
            r = img_data["rect"]
            if r.x0 <= px <= r.x1 and r.y0 <= py <= r.y1:
                def _del_img(btn, _key=key, _j=j, _msg=None):
                    if _msg and _msg.standardButton(btn) == QMessageBox.Yes:
                        del self.image_annotations[_key][_j]
                        if not self.image_annotations[_key]:
                            del self.image_annotations[_key]
                        self.is_saved = False
                        self._render()
                msg = QMessageBox(self)
                msg.setWindowTitle("画像削除")
                msg.setText("この画像を削除しますか？")
                msg.setStandardButtons(QMessageBox.Yes | QMessageBox.No)
                msg.setModal(False)
                msg.buttonClicked.connect(lambda b, m=msg: _del_img(b, _msg=m))
                msg.show()
                return

        # コメントの削除
        for j, c in enumerate(self.comments_data.get(key, [])):
            if c["rect"].x0 <= px <= c["rect"].x1 and c["rect"].y0 <= py <= c["rect"].y1:
                def _del_comment(btn, _key=key, _j=j, _txt=c["text"], _msg=None):
                    if _msg and _msg.standardButton(btn) == QMessageBox.Yes:
                        del self.comments_data[_key][_j]
                        self.is_saved = False
                        self._render()
                msg = QMessageBox(self)
                msg.setWindowTitle("コメント削除")
                msg.setText(f"「{c['text']}」を削除しますか？")
                msg.setStandardButtons(QMessageBox.Yes | QMessageBox.No)
                msg.setModal(False)
                msg.buttonClicked.connect(lambda b, m=msg: _del_comment(b, _msg=m))
                msg.show()
                return

    # ═══════════════════════════════════════
    # チェック印・コメント・画像
    # ═══════════════════════════════════════

    def _add_tick(self, pos, view, side):
        if side == "right" or not self.doc1:
            return
        idx, px, py = self._canvas_to_pdf(pos, view, side)
        if idx is not None:
            self.ticks_data[side].setdefault(idx, []).append((px, py))
            self._render()

    def _add_comment(self, start_pos, end_pos):
        x1 = min(start_pos.x(), end_pos.x())
        y1 = min(start_pos.y(), end_pos.y())
        x2 = max(start_pos.x(), end_pos.x())
        y2 = max(start_pos.y(), end_pos.y())

        idx, px0, py0 = self._canvas_to_pdf(
            QPointF(x1, y1), self.view_right, "right", already_scene=True)
        _,   px1, py1 = self._canvas_to_pdf(
            QPointF(x2, y2), self.view_right, "right", already_scene=True)

        if idx is None:
            if self.temp_rect_item:
                self.scene_right.removeItem(self.temp_rect_item)
                self.temp_rect_item = None
            return

        self.drag_start_pos = None
        self.is_dragging    = False

        dialog = QInputDialog(self)
        dialog.setWindowTitle("指示入力")
        dialog.setLabelText(f"{idx + 1}ページへの指示:")
        dialog.setModal(False)
        dialog.resize(500, 150)

        def on_accepted():
            text = dialog.textValue()
            if text:
                key = (idx, "right")
                self.comments_data.setdefault(key, []).append({
                    "rect": fitz.Rect(px0, py0, px1, py1),
                    "text": text,
                    "title": "指示",
                })
                self.is_saved = False
                self._toggle_comment_mode()
            if self.temp_rect_item:
                sc = self.temp_rect_item.scene()
                if sc:
                    sc.removeItem(self.temp_rect_item)
                self.temp_rect_item = None
            self._render()

        def on_rejected():
            if self.temp_rect_item:
                sc = self.temp_rect_item.scene()
                if sc:
                    sc.removeItem(self.temp_rect_item)
                self.temp_rect_item = None
            self._render()

        dialog.accepted.connect(on_accepted)
        dialog.rejected.connect(on_rejected)
        dialog.show()

    def _capture_image(self, start_pos, end_pos):
        if not self.doc1:
            return
        x1 = min(start_pos.x(), end_pos.x())
        y1 = min(start_pos.y(), end_pos.y())
        x2 = max(start_pos.x(), end_pos.x())
        y2 = max(start_pos.y(), end_pos.y())
        idx, px0, py0 = self._canvas_to_pdf(
            QPointF(x1, y1), self.view_left, "left", already_scene=True)
        _,   px1, py1 = self._canvas_to_pdf(
            QPointF(x2, y2), self.view_left, "left", already_scene=True)
        if idx is not None:
            clip = fitz.Rect(px0, py0, px1, py1)
            pix = self.doc1[idx].get_pixmap(matrix=fitz.Matrix(3, 3), clip=clip)
            self.captured_image = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
            self.drag_start_pos = None
            self.is_dragging    = False
            self.btn_image.setText("画像貼付: ON（右側をクリック）")

    def _paste_image(self, pos):
        if not self.doc2 or not self.captured_image:
            return
        idx, px, py = self._canvas_to_pdf(pos, self.view_right, "right")
        if idx is None:
            return
        img_w = self.captured_image.width  / 3.0
        img_h = self.captured_image.height / 3.0
        page_rect = self.doc2[idx].rect

        nx0 = px
        ny0 = py
        nx1 = px + img_w
        ny1 = py + img_h
        if nx1 > page_rect.x1: nx0 = page_rect.x1 - img_w; nx1 = page_rect.x1
        if ny1 > page_rect.y1: ny0 = page_rect.y1 - img_h; ny1 = page_rect.y1
        if nx0 < page_rect.x0: nx0 = page_rect.x0; nx1 = page_rect.x0 + img_w
        if ny0 < page_rect.y0: ny0 = page_rect.y0; ny1 = page_rect.y0 + img_h
        if nx1 > page_rect.x1: nx1 = page_rect.x1
        if ny1 > page_rect.y1: ny1 = page_rect.y1

        buf = io.BytesIO()
        self.captured_image.save(buf, format="PNG")
        key = (idx, "right")
        self.image_annotations.setdefault(key, []).append({
            "rect": fitz.Rect(nx0, ny0, nx1, ny1),
            "image_data": buf.getvalue(),
            "title": "画像貼付",
        })
        self.is_saved = False
        self.captured_image = None
        self.drag_start_pos = None
        self.is_dragging    = False
        self._toggle_image_mode()

    # ═══════════════════════════════════════
    # 座標変換
    # ═══════════════════════════════════════

    def _canvas_to_pdf(self, pos, view, side, already_scene=False):
        doc = self.doc1 if side == "left" else self.doc2
        if doc is None:
            return None, 0, 0
        scroll_x = self.scroll_x_left if side == "left" else self.scroll_x_right
        scroll_y = self.scroll_y_left if side == "left" else self.scroll_y_right
        zoom     = self.zoom_left      if side == "left" else self.zoom_right
        vh       = view.height()

        # ─── 重要：viewport座標 → scene座標へ変換 ───────────────────────────────
        # draw_side はアイテムを scene 座標に配置する（mapToScene ベースの x_tl/y_tl）。
        # event.pos() は viewport 座標なので、そのまま比較すると mapped.x()/y() の分だけ
        # ずれる（Qtのデフォルト AlignCenter で scene がビューポート内に収まる場合に発生）。
        # already_scene=True の場合は既にシーン座標（mapToScene済み）なのでそのまま使う。
        if already_scene:
            cx, cy = float(pos.x()), float(pos.y())
        else:
            from PySide6.QtCore import QPoint
            if hasattr(pos, 'toPoint'):
                scene_pos = view.mapToScene(pos.toPoint())
            else:
                scene_pos = view.mapToScene(QPoint(int(pos.x()), int(pos.y())))
            cx, cy = scene_pos.x(), scene_pos.y()
        # ────────────────────────────────────────────────────────────────────────

        # draw_side と同じ mapped_rect を取得（座標基準を完全一致させる）
        mapped = view.mapToScene(view.viewport().rect()).boundingRect()

        if self.view_mode == "single":
            i = self.current_page_idx if side == "left" else self.page_idx_right
            if i >= len(doc):
                return None, 0, 0
            rect = self._trimmed_rect(i) if side == "left" else doc[i].rect
            pw, ph = rect.width * zoom, rect.height * zoom
            # draw_side と完全に同じ式
            x_tl = mapped.center().x() - pw / 2 + scroll_x
            y_tl = mapped.center().y() - ph / 2 + scroll_y
            if x_tl <= cx <= x_tl + pw and y_tl <= cy <= y_tl + ph:
                return i, (cx - x_tl) / zoom + rect.x0, (cy - y_tl) / zoom + rect.y0
            return None, 0, 0

        else:  # continuous
            current_pos_x = mapped.x() + mapped.width() / 2 + scroll_x
            for i in range(len(doc)):
                rect = self._trimmed_rect(i) if side == "left" else doc[i].rect
                pw = rect.width  * zoom
                ph = rect.height * zoom
                # draw_side と完全に同じ式（scene 座標）
                x_tl = current_pos_x - pw
                y_tl = mapped.y() + vh / 2 - ph / 2 + scroll_y
                if x_tl <= cx <= x_tl + pw and y_tl <= cy <= y_tl + ph:
                    return i, (cx - x_tl) / zoom + rect.x0, (cy - y_tl) / zoom + rect.y0
                current_pos_x -= pw + self.page_margin
        return None, 0, 0

    # ═══════════════════════════════════════
    # OCR
    # ═══════════════════════════════════════

    def _execute_ocr(self):
        if not OCR_AVAILABLE or not self.doc1 or not self.doc2:
            return
        idx, px, py = self._canvas_to_pdf(self.last_mouse_pos, self.view_left, "left")
        if idx is None:
            return
        clip = fitz.Rect(px - 10, py - 10, px + 10, py + 10)
        pix  = self.doc1[idx].get_pixmap(matrix=fitz.Matrix(3, 3), clip=clip)
        img  = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
        img  = ImageEnhance.Contrast(img).enhance(2.5)
        try:
            ann = ocrmac.OCR(img, recognition_level="accurate",
                             language_preference=["ja-JP"]).recognize()
            if not ann:
                self.dream_rects = []; return
            char = re.sub(r"[^\u3040-\u309F\u30A0-\u30FF\u4E00-\u9FFF]", "",
                          ann[0][0])[:1]
            if not char:
                self.dream_rects = []; return
            r_idx, r_px, r_py = self._canvas_to_pdf(
                self.mirror_pos, self.view_right, "right")
            if r_idx is not None:
                res = self.doc2[r_idx].search_for(
                    char, clip=fitz.Rect(r_px - 50, r_py - 300, r_px + 50, r_py + 300))
                if res:
                    self.label_ocr.setText(f"OCR: {char}")
                    best = min(res, key=lambda r:
                               abs(r.y0 - r_py) * 0.5 + abs(r.x0 - r_px) * 2)
                    self.dream_rects = [(r_idx, best)]
                else:
                    self.dream_rects = []
            else:
                self.dream_rects = []
        except Exception:
            self.dream_rects = []
        self._render()

    # ═══════════════════════════════════════
    # 保存
    # ═══════════════════════════════════════

    def _save(self):
        if self.current_save_path:
            self._execute_save(self.current_save_path)
        else:
            self._save_as()

    def _save_as(self):
        if not self.pdf2_path:
            return
        base = os.path.splitext(os.path.basename(self.pdf2_path))[0]
        default_dir = os.path.dirname(self.pdf2_path)
        path, _ = QFileDialog.getSaveFileName(
            self, "名前を付けて保存", os.path.join(default_dir, f"{base}_指示.pdf"), "PDF (*.pdf)")
        if path:
            self.current_save_path = path
            self._execute_save(path)

    def _execute_save(self, path: str):
        if not self.pdf2_path or not self.doc2:
            return

        # PDFを一旦閉じる
        self.doc2.close()
        self.doc2 = None
        self.cache_right.clear()

        tmp = path + ".tmp"
        try:
            # 常に「注釈なし原本」をベースに開く。保存済みファイルをベースにすると
            # insert_imageで埋め込んだ画像がコンテンツストリームに累積して倍増するため。
            base_path = self.pdf2_base_path if (self.pdf2_base_path and os.path.exists(self.pdf2_base_path)) else self.pdf2_path
            out = fitz.open(base_path)

            # 既存の指示注釈を削除
            for page in out:
                for annot in list(page.annots()):
                    if annot.info.get("title") in ("指示", "指示エリア", "画像貼付"):
                        page.delete_annot(annot)

            # コメント書き込み
            for (p_idx, s), comms in self.comments_data.items():
                if s != "right" or p_idx >= len(out):
                    continue
                page = out[p_idx]
                for c in comms:
                    annot = page.add_rect_annot(c["rect"])
                    annot.set_colors(fill=(1, 1, 0))
                    annot.set_opacity(0.4)
                    annot.set_flags(4)
                    annot.set_info(content=c.get("text", ""), title="指示")
                    annot.update()

            # 画像書き込み
            for (p_idx, s), images in self.image_annotations.items():
                if s != "right" or p_idx >= len(out):
                    continue
                page = out[p_idx]
                for img_data in images:
                    if not img_data.get("image_data"):
                        continue
                    page.insert_image(img_data["rect"], stream=img_data["image_data"])
                    b = page.add_rect_annot(img_data["rect"])
                    b.set_colors(stroke=(1, 0, 0))
                    b.set_border(width=1.5, dashes=None)
                    b.set_flags(4)
                    b.set_info(content="画像貼付", title="画像貼付")
                    b.update()

            # メタデータに元PDFパスを記録。再起動後に開いたときに参照する。
            out.set_metadata({
                "producer": "NaikouPDF_Annotated",
                "keywords": base_path,
            })
            out.save(tmp)
            out.close()

            if os.path.exists(path):
                os.remove(path)
            os.rename(tmp, path)

            # 保存後に再オープン（pdf2_base_pathは原本を指したまま維持）
            self.pdf2_path = path
            self.doc2 = fitz.open(path)
            self.is_saved = True
            QMessageBox.information(self, "完了", f"保存しました:\n{os.path.basename(path)}")
            self._render()

        except Exception as e:
            import traceback
            traceback.print_exc()
            if self.doc2 is None:
                self.doc2 = fitz.open(self.pdf2_path)
            QMessageBox.critical(self, "エラー", f"保存に失敗しました:\n{e}")

    # ═══════════════════════════════════════
    # 終了処理
    # ═══════════════════════════════════════

    def closeEvent(self, event):
        has_unsaved = (self.comments_data or self.image_annotations) and not self.is_saved
        if has_unsaved:
            msg = QMessageBox(self)
            msg.setWindowTitle("確認")
            msg.setText("指示が保存されていません。")
            msg.setInformativeText("保存してから閉じますか？")
            save_btn    = msg.addButton("保存する",          QMessageBox.AcceptRole)
            discard_btn = msg.addButton("保存しないで閉じる", QMessageBox.DestructiveRole)
            msg.addButton("キャンセル",                      QMessageBox.RejectRole)
            msg.setDefaultButton(save_btn)
            msg.exec()
            clicked = msg.clickedButton()
            if clicked == save_btn:
                self._save()
                event.accept()
            elif clicked == discard_btn:
                event.accept()
            else:
                event.ignore()
        else:
            event.accept()


# ─────────────────────────────────────────
# エントリポイント
# ─────────────────────────────────────────
if __name__ == "__main__":
    QApplication.setHighDpiScaleFactorRoundingPolicy(
        Qt.HighDpiScaleFactorRoundingPolicy.PassThrough)
    os.environ["QT_ENABLE_HIGHDPI_SCALING"] = "1"
    QApplication.setAttribute(Qt.AA_EnableHighDpiScaling, True)
    QApplication.setAttribute(Qt.AA_UseHighDpiPixmaps, True)

    app = QApplication(sys.argv)
    viewer = NaikouPDF()
    sys.exit(app.exec())