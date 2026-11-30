/* KiDraw - ES5 only (no let/const/arrow functions) for Mesquite WebKit. */
(function () {
  "use strict";

  /* ---------- Constants ---------- */
  var TOP = 94;                       /* height of the top bar, px */
  var SLOT_COUNT = 6;
  var META_KEY = "kindleDraw.v2.meta";
  var SLOT_PREFIX = "kindleDraw.v2.slot.";
  var OLD_KEY = "kindleDraw.savedDrawing.v1";
  var MAX_UNDO = 5;                   /* full-canvas snapshots; memory heavy on e-ink devices */
  var THUMB_W = 160;
  var FILL_TOLERANCE = 120;           /* sum of R+G+B difference treated as "same color" */
  var GROW_PASSES = 3;                /* how many pixels deep fill grows into anti-aliased edges */
  var MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];

  /* ---------- Elements ---------- */
  function $(id) { return document.getElementById(id); }
  var canvas = $("paper");
  var ctx = canvas.getContext("2d");
  var overlay = $("overlay");         /* transparent layer for live shape preview + input */
  var octx = overlay.getContext("2d");
  var menu = $("menu");
  var statusEl = $("status");
  var tabTools = $("tabTools");
  var tabSlots = $("tabSlots");
  var panelTools = $("panelTools");
  var panelSlots = $("panelSlots");
  var topUndo = $("topUndo");
  var topRedo = $("topRedo");
  var fillToggle = $("fillToggle");
  var dot = $("dot");
  var sizeLabel = $("sizeLabel");
  var slotGrid = $("slotGrid");
  var storageInfo = $("storageInfo");
  var swatches = document.getElementsByClassName("swatch");
  var presets = document.getElementsByClassName("preset");
  var toolBtns = document.getElementsByClassName("tool");

  /* ---------- State ---------- */
  var color = "#000000";
  var brush = 8;
  var tool = "pen";                   /* pen | eraser | line | rect | oval | triangle | fill */
  var filled = false;                 /* shapes: filled or outline */
  var drawing = false;
  var shapeActive = false;
  var usingMouse = false;
  var lastTouchTime = 0;
  var lastX = 0, lastY = 0, midX = 0, midY = 0, startX = 0, startY = 0;
  var undoStack = [];
  var redoStack = [];
  var openPanel = null;               /* null | "tools" | "slots" */
  var armedKey = null;                /* pending two-tap confirmation, e.g. "del3" */
  var armedTimer = null;
  var busy = false;
  var initialized = false;
  var lastErr = "";
  var meta = {};
  var refs = {};                      /* slot number -> DOM references */
  var activeTouchId;

  function say(message) { statusEl.textContent = message; }
  function isShape(t) { return t === "line" || t === "rect" || t === "oval" || t === "triangle"; }

  /* ---------- Safe localStorage ---------- */
  function lsGet(k) { try { return window.localStorage.getItem(k); } catch (e) { return null; } }
  function lsSet(k, v) {
    try { window.localStorage.setItem(k, v); return true; }
    catch (e) { lastErr = (e && (e.name || e.message)) ? String(e.name || e.message) : "error"; return false; }
  }
  function lsDel(k) { try { window.localStorage.removeItem(k); } catch (e) { } }

  function usedKB() {
    try {
      var ls = window.localStorage, total = 0;
      for (var i = 0; i < ls.length; i++) {
        var k = ls.key(i);
        total += k.length + String(ls.getItem(k) || "").length;
      }
      return Math.round(total / 1024);
    } catch (e) { return -1; }
  }
  function updateStorageInfo() {
    var u = usedKB();
    storageInfo.textContent = u >= 0 ? "(storage used: " + u + " KB)" : "";
  }
  /* ---------- Compact storage ----------
     localStorage is limited by CHARACTER count, and a base64 data URL spends one
     character per 6 bits. Packing the image bytes 15 bits per character
     (chars 0x100..0x80FF: no surrogates, no control characters) stores the same
     picture in about 40% of the space, losslessly. */
  var PACK_BASE = 0x100;

  function packBytes(bin) {
    var out = [], chunk = [], buf = 0, bits = 0, i, v;
    for (i = 0; i < bin.length; i++) {
      buf = (buf << 8) | (bin.charCodeAt(i) & 255);
      bits += 8;
      while (bits >= 15) {
        bits -= 15;
        v = (buf >> bits) & 0x7FFF;
        buf &= (1 << bits) - 1;
        chunk.push(PACK_BASE + v);
        if (chunk.length >= 4096) { out.push(String.fromCharCode.apply(null, chunk)); chunk = []; }
      }
    }
    if (bits > 0) chunk.push(PACK_BASE + ((buf << (15 - bits)) & 0x7FFF));
    if (chunk.length) out.push(String.fromCharCode.apply(null, chunk));
    return out.join("");
  }

  function unpackBytes(str, len) {
    var out = [], chunk = [], buf = 0, bits = 0, n = 0, i, v;
    for (i = 0; i < str.length && n < len; i++) {
      v = str.charCodeAt(i) - PACK_BASE;
      if (v < 0 || v > 0x7FFF) return null;
      buf = (buf << 15) | v;
      bits += 15;
      while (bits >= 8 && n < len) {
        bits -= 8;
        chunk.push((buf >> bits) & 255);
        buf &= (1 << bits) - 1;
        n++;
        if (chunk.length >= 4096) { out.push(String.fromCharCode.apply(null, chunk)); chunk = []; }
      }
    }
    if (n !== len) return null;
    if (chunk.length) out.push(String.fromCharCode.apply(null, chunk));
    return out.join("");
  }

  /* "data:image/png;base64,...." -> "P1P:<bytes>:<packed chars>"  (J = jpeg). Null if not possible. */
  function packDataUrl(url) {
    var c = url.indexOf(",");
    if (c < 0 || c > 40) return null;
    var head = url.substring(0, c);
    var mime = head.indexOf("image/png") >= 0 ? "P" : (head.indexOf("image/jpeg") >= 0 ? "J" : "");
    if (!mime || head.indexOf(";base64") < 0) return null;
    try {
      var bin = window.atob(url.substring(c + 1));
      return "P1" + mime + ":" + bin.length + ":" + packBytes(bin);
    } catch (e) { return null; }
  }

  /* Stored string -> data URL for <img>. Older versions stored a plain data URL. */
  function decodeSlot(str) {
    if (!str) return null;
    if (str.charAt(0) === "P" && str.charAt(1) === "1" && str.charAt(3) === ":") {
      var mime = str.charAt(2) === "J" ? "image/jpeg" : "image/png";
      var c2 = str.indexOf(":", 4);
      if (c2 < 0) return null;
      var len = parseInt(str.substring(4, c2), 10);
      if (!(len > 0)) return null;
      var bin = unpackBytes(str.substring(c2 + 1), len);
      if (bin === null) return null;
      try { return "data:" + mime + ";base64," + window.btoa(bin); } catch (e) { return null; }
    }
    return str;
  }

  /* Roughly how many characters can still be stored (only used to explain a failed save). */
  function probeFree() {
    var key = "kindleDraw.probe", lo = 0, size = 16384, hi, i, mid;
    function tryLen(n) { lsDel(key); return lsSet(key, new Array(n + 1).join("x")); }
    while (size <= 8388608) {
      if (tryLen(size)) { lo = size; size *= 2; } else break;
    }
    hi = size;
    for (i = 0; i < 9 && hi - lo > 4096; i++) {
      mid = Math.floor((lo + hi) / 2);
      if (tryLen(mid)) lo = mid; else hi = mid;
    }
    lsDel(key);
    return lo;
  }
  function kb(chars) { return Math.round(chars / 1024) + " KB"; }

  function readMeta() {
    var raw = lsGet(META_KEY);
    if (!raw) return {};
    try {
      var m = JSON.parse(raw);
      return (m && typeof m === "object") ? m : {};
    } catch (e) { return {}; }
  }
  function writeMeta() { return lsSet(META_KEY, JSON.stringify(meta)); }

  /* ---------- Layout ---------- */
  function updateLayout() {
    var w = window.innerWidth || 1264;
    var h = window.innerHeight || 1680;
    var newH = Math.max(100, h - TOP);

    /* Only touch the pixel buffer when the screen itself changes size.
       Opening the menu never changes it, so drawings are never disturbed. */
    if (canvas.width !== w || canvas.height !== newH) {
      var old = null;
      if (initialized) {
        old = document.createElement("canvas");
        old.width = canvas.width;
        old.height = canvas.height;
        old.getContext("2d").drawImage(canvas, 0, 0);
      }
      canvas.width = w;
      canvas.height = newH;
      ctx = canvas.getContext("2d");
      ctx.fillStyle = "#ffffff";
      ctx.fillRect(0, 0, w, newH);
      if (old) ctx.drawImage(old, 0, 0);      /* keep drawing 1:1, never stretch it */
      overlay.width = w;
      overlay.height = newH;
      octx = overlay.getContext("2d");
      undoStack = [];                          /* old snapshots no longer match the size */
      redoStack = [];
      updateUndoButtons();
    }

    /* A canvas is a replaced element: top+bottom alone won't stretch it, so size it explicitly. */
    var els = [canvas, overlay];
    for (var e = 0; e < els.length; e++) {
      els[e].style.top = TOP + "px";
      els[e].style.width = w + "px";
      els[e].style.height = newH + "px";
    }
    menu.style.maxHeight = newH + "px";

    /* Size the slot thumbnails so both rows of cards fit on screen. */
    var cardInner = Math.floor((w - 24) / 3) - 8 - 12 - 4;
    var ideal = Math.round(cardInner * newH / w);
    var room = Math.floor((newH - 420) / 2);
    var thumbH = Math.max(60, Math.min(ideal, room));
    for (var n = 1; n <= SLOT_COUNT; n++) {
      if (refs[n]) refs[n].thumb.style.height = thumbH + "px";
    }

    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    initialized = true;
  }

  /* ---------- Undo / redo ---------- */
  function updateUndoButtons() {
    topUndo.disabled = undoStack.length === 0;
    topRedo.disabled = redoStack.length === 0;
  }

  function grab() { return ctx.getImageData(0, 0, canvas.width, canvas.height); }

  function snapshot() {
    try {
      undoStack.push(grab());
      if (undoStack.length > MAX_UNDO) undoStack.shift();
    } catch (e) { undoStack = []; }
    redoStack = [];
    updateUndoButtons();
  }

  function undo() {
    if (!undoStack.length) { say("Nothing to undo"); return; }
    try {
      redoStack.push(grab());
      if (redoStack.length > MAX_UNDO) redoStack.shift();
    } catch (e) { redoStack = []; }
    ctx.putImageData(undoStack.pop(), 0, 0);
    updateUndoButtons();
    say("Undone");
  }

  function redo() {
    if (!redoStack.length) { say("Nothing to redo"); return; }
    try {
      undoStack.push(grab());
      if (undoStack.length > MAX_UNDO) undoStack.shift();
    } catch (e) { undoStack = []; }
    ctx.putImageData(redoStack.pop(), 0, 0);
    updateUndoButtons();
    say("Redone");
  }

  /* ---------- Shapes ---------- */
  function inkColor() { return tool === "eraser" ? "#ffffff" : color; }

  function ellipsePath(c, x1, y1, x2, y2) {
    var cx = (x1 + x2) / 2, cy = (y1 + y2) / 2;
    var rx = Math.abs(x2 - x1) / 2, ry = Math.abs(y2 - y1) / 2;
    var k = 0.5522847498;                       /* bezier circle constant; ellipse() is missing on old WebKit */
    c.beginPath();
    c.moveTo(cx + rx, cy);
    c.bezierCurveTo(cx + rx, cy + k * ry, cx + k * rx, cy + ry, cx, cy + ry);
    c.bezierCurveTo(cx - k * rx, cy + ry, cx - rx, cy + k * ry, cx - rx, cy);
    c.bezierCurveTo(cx - rx, cy - k * ry, cx - k * rx, cy - ry, cx, cy - ry);
    c.bezierCurveTo(cx + k * rx, cy - ry, cx + rx, cy - k * ry, cx + rx, cy);
    c.closePath();
  }

  function drawShape(c, t, x1, y1, x2, y2) {
    var ink = inkColor();
    c.strokeStyle = ink;
    c.fillStyle = ink;
    c.lineWidth = brush;
    c.lineCap = "round";
    c.lineJoin = (t === "line" || t === "oval") ? "round" : "miter";
    c.beginPath();
    if (t === "line") {
      c.moveTo(x1, y1);
      c.lineTo(x2, y2);
      c.stroke();
      return;
    }
    if (t === "rect") {
      c.rect(Math.min(x1, x2), Math.min(y1, y2), Math.abs(x2 - x1), Math.abs(y2 - y1));
    } else if (t === "oval") {
      ellipsePath(c, x1, y1, x2, y2);
    } else if (t === "triangle") {
      c.moveTo((x1 + x2) / 2, y1);
      c.lineTo(x2, y2);
      c.lineTo(x1, y2);
      c.closePath();
    }
    if (filled) c.fill();
    c.stroke();
  }

  function clearOverlay() { octx.clearRect(0, 0, overlay.width, overlay.height); }

  /* ---------- Flood fill (scanline) ---------- */
  function hexToRgb(h) {
    return [parseInt(h.substr(1, 2), 16), parseInt(h.substr(3, 2), 16), parseInt(h.substr(5, 2), 16)];
  }

  /* Returns true if any pixels changed.
     Pass 1: scanline fill of everything within FILL_TOLERANCE of the tapped color.
     Pass 2: "edge grow" - anti-aliased pixels along a line's edge are a blend of the
     line and the background, too different to match in pass 1, so they were left as
     a blank halo. Pixels next to the filled area that get steadily darker toward a
     line are therefore absorbed (up to GROW_PASSES pixels deep), leaving the line
     core itself untouched. */
  function floodFill(px, py) {
    var w = canvas.width, h = canvas.height;
    var x = Math.floor(px), y = Math.floor(py);
    if (x < 0 || y < 0 || x >= w || y >= h) return false;

    var img = ctx.getImageData(0, 0, w, h);
    var d = img.data;
    var i0 = (y * w + x) * 4;
    var tr = d[i0], tg = d[i0 + 1], tb = d[i0 + 2];
    var fc = hexToRgb(inkColor());
    var fr = fc[0], fg = fc[1], fb = fc[2];
    if (tr === fr && tg === fg && tb === fb) return false;   /* already that color */

    var vis = new Uint8Array(w * h);
    /* Only ever called on pixels not yet painted, so d[] still holds original colors. */
    function dist(i) {
      var dr = d[i] - tr, dg = d[i + 1] - tg, db = d[i + 2] - tb;
      if (dr < 0) dr = -dr;
      if (dg < 0) dg = -dg;
      if (db < 0) db = -db;
      return dr + dg + db;
    }
    function paint(pos) {
      var p = pos * 4;
      vis[pos] = 1;
      d[p] = fr; d[p + 1] = fg; d[p + 2] = fb; d[p + 3] = 255;
    }

    var edge = [];                                /* unfilled pixels touching the filled area */
    var stack = [x, y];
    while (stack.length) {
      var cy = stack.pop();
      var cx = stack.pop();
      var base = cy * w;
      if (vis[base + cx] || dist((base + cx) * 4) > FILL_TOLERANCE) continue;

      var l = cx, r = cx;
      while (l > 0 && !vis[base + l - 1] && dist((base + l - 1) * 4) <= FILL_TOLERANCE) l--;
      while (r < w - 1 && !vis[base + r + 1] && dist((base + r + 1) * 4) <= FILL_TOLERANCE) r++;

      var i;
      for (i = l; i <= r; i++) paint(base + i);
      if (l > 0) edge.push(base + l - 1);
      if (r < w - 1) edge.push(base + r + 1);

      for (var dy = -1; dy <= 1; dy += 2) {
        var ny = cy + dy;
        if (ny < 0 || ny >= h) continue;
        var nb = ny * w, span = false;
        for (i = l; i <= r; i++) {
          var np = nb + i;
          if (!vis[np] && dist(np * 4) <= FILL_TOLERANCE) {
            if (!span) { stack.push(i, ny); span = true; }
          } else {
            span = false;
            if (!vis[np]) edge.push(np);
          }
        }
      }
    }

    /* Pass 2: grow into the anti-aliased halo. */
    var cand = edge, pass, k, pos;
    for (pass = 0; pass < GROW_PASSES && cand.length; pass++) {
      var grown = [];
      for (k = 0; k < cand.length; k++) {
        pos = cand[k];
        if (vis[pos]) continue;
        var pd = dist(pos * 4);
        var px2 = pos % w;
        var darker = false;
        if (px2 > 0 && !vis[pos - 1] && dist((pos - 1) * 4) > pd + 8) darker = true;
        else if (px2 < w - 1 && !vis[pos + 1] && dist((pos + 1) * 4) > pd + 8) darker = true;
        else if (pos >= w && !vis[pos - w] && dist((pos - w) * 4) > pd + 8) darker = true;
        else if (pos < w * (h - 1) && !vis[pos + w] && dist((pos + w) * 4) > pd + 8) darker = true;
        if (darker) grown.push(pos);
      }
      var next = [];
      for (k = 0; k < grown.length; k++) {
        pos = grown[k];
        if (vis[pos]) continue;
        paint(pos);
        var gx = pos % w;
        if (gx > 0 && !vis[pos - 1]) next.push(pos - 1);
        if (gx < w - 1 && !vis[pos + 1]) next.push(pos + 1);
        if (pos >= w && !vis[pos - w]) next.push(pos - w);
        if (pos < w * (h - 1) && !vis[pos + w]) next.push(pos + w);
      }
      cand = next;
    }

    ctx.putImageData(img, 0, 0);
    return true;
  }

  function doFill(x, y) {
    if (busy) return;
    busy = true;
    say("Filling...");
    setTimeout(function () {                      /* let the status paint before the heavy work */
      try {
        snapshot();
        if (floodFill(x, y)) { say("Filled"); }
        else { undoStack.pop(); updateUndoButtons(); say("Nothing to fill"); }
      } catch (e) { say("Fill failed"); }
      busy = false;
    }, 40);
  }

  /* ---------- Drawing ---------- */
  function beginStroke(x, y) {
    if (tool === "fill") { doFill(x, y); return; }
    snapshot();
    lastX = x; lastY = y; midX = x; midY = y; startX = x; startY = y;
    drawing = true;
    if (isShape(tool)) {
      shapeActive = true;
      say("Drag to draw");
      return;
    }
    ctx.beginPath();
    ctx.arc(x, y, Math.max(1, brush / 2), 0, Math.PI * 2, false);
    ctx.fillStyle = inkColor();
    ctx.fill();
    say(tool === "eraser" ? "Erasing" : "Drawing");
  }

  function moveStroke(x, y) {
    var dx = x - lastX, dy = y - lastY;
    if (dx * dx + dy * dy < 2) return;            /* ignore sub-pixel jitter */
    if (shapeActive) {
      lastX = x; lastY = y;
      clearOverlay();
      drawShape(octx, tool, startX, startY, x, y);
      return;
    }
    var mx = (lastX + x) / 2, my = (lastY + y) / 2;
    /* Quadratic curve through midpoints = smooth lines instead of jagged segments */
    ctx.beginPath();
    ctx.moveTo(midX, midY);
    ctx.quadraticCurveTo(lastX, lastY, mx, my);
    ctx.strokeStyle = inkColor();
    ctx.lineWidth = brush;
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    ctx.stroke();
    midX = mx; midY = my; lastX = x; lastY = y;
  }

  function endStroke() {
    if (!drawing) return;
    if (shapeActive) {
      var moved = Math.abs(lastX - startX) + Math.abs(lastY - startY) > 3;
      clearOverlay();
      if (moved) {
        drawShape(ctx, tool, startX, startY, lastX, lastY);
        say("Ready");
      } else {                                     /* a plain tap made no shape: drop its snapshot */
        undoStack.pop();
        updateUndoButtons();
        say("Drag to draw a shape");
      }
      shapeActive = false;
    } else {
      ctx.beginPath();
      ctx.moveTo(midX, midY);
      ctx.lineTo(lastX, lastY);
      ctx.strokeStyle = inkColor();
      ctx.lineWidth = brush;
      ctx.lineCap = "round";
      ctx.stroke();
      say("Ready");
    }
    drawing = false;
    usingMouse = false;
  }

  function cancelStroke() {
    if (!drawing) return;
    if (shapeActive) {
      clearOverlay();
      undoStack.pop();
      updateUndoButtons();
      shapeActive = false;
      drawing = false;
      usingMouse = false;
      say("Cancelled");
    } else {
      endStroke();
    }
  }

  function localPoint(src) {
    var rect = canvas.getBoundingClientRect();
    var rw = rect.width || canvas.width;
    var rh = rect.height || canvas.height;
    return {
      x: (src.clientX - rect.left) * canvas.width / rw,
      y: (src.clientY - rect.top) * canvas.height / rh
    };
  }

  function findTouch(list, id) {
    if (!list) return null;
    for (var i = 0; i < list.length; i++) {
      if (list[i].identifier === id) return list[i];
    }
    return null;
  }

  function onTouchStart(e) {
    e.preventDefault();
    lastTouchTime = new Date().getTime();
    if (drawing) return;                         /* ignore a second finger mid-stroke */
    var t = e.changedTouches && e.changedTouches[0];
    if (!t) return;
    activeTouchId = t.identifier;
    var p = localPoint(t);
    beginStroke(p.x, p.y);
  }
  function onTouchMove(e) {
    e.preventDefault();
    lastTouchTime = new Date().getTime();
    if (!drawing || usingMouse) return;
    var t = findTouch(e.changedTouches, activeTouchId);
    if (!t) return;
    var p = localPoint(t);
    moveStroke(p.x, p.y);
  }
  function onTouchEnd(e) {
    e.preventDefault();
    lastTouchTime = new Date().getTime();
    if (!drawing || usingMouse) return;
    var t = findTouch(e.changedTouches, activeTouchId);
    if (!t) return;
    var p = localPoint(t);
    moveStroke(p.x, p.y);
    endStroke();
  }
  function onTouchCancel(e) {
    e.preventDefault();
    lastTouchTime = new Date().getTime();
    if (!drawing || usingMouse) return;
    if (!findTouch(e.changedTouches, activeTouchId)) return;
    cancelStroke();
  }

  /* Browsers fire emulated mouse events after touches; ignore those so strokes aren't doubled. */
  function recentTouch() { return (new Date().getTime() - lastTouchTime) < 800; }

  function onMouseDown(e) {
    if (recentTouch() || drawing) return;
    if (e.button !== undefined && e.button !== 0) return;
    e.preventDefault();
    usingMouse = true;
    var p = localPoint(e);
    beginStroke(p.x, p.y);
    if (!drawing) usingMouse = false;            /* e.g. the Fill tool never starts a stroke */
  }
  function onMouseMove(e) {
    if (!drawing || !usingMouse) return;
    e.preventDefault();
    var p = localPoint(e);
    moveStroke(p.x, p.y);
  }
  function onMouseUp(e) {
    if (drawing && usingMouse) {
      if (e && e.clientX !== undefined) {
        var p = localPoint(e);
        moveStroke(p.x, p.y);
      }
      endStroke();
    }
  }

  /* ---------- Two-tap confirmation ---------- */
  function slotOfKey(key) { return parseInt(String(key).replace(/\D/g, ""), 10); }

  function disarm() {
    if (armedTimer) { clearTimeout(armedTimer); armedTimer = null; }
    var old = armedKey;
    armedKey = null;
    if (old) updateSlot(slotOfKey(old));
  }

  /* Returns true when this is the confirming (second) tap. */
  function confirmed(key) {
    if (armedKey === key) { disarm(); return true; }
    disarm();
    armedKey = key;
    armedTimer = setTimeout(disarm, 3500);
    updateSlot(slotOfKey(key));
    return false;
  }

  /* ---------- Panels ---------- */
  function showPanel(name) {
    disarm();
    openPanel = name;
    menu.className = name ? "" : "closed";
    panelTools.className = "panel" + (name === "tools" ? "" : " hidden");
    panelSlots.className = "panel" + (name === "slots" ? "" : " hidden");
    tabTools.className = "top" + (name === "tools" ? " on" : "");
    tabSlots.className = "top" + (name === "slots" ? " on" : "");
    tabTools.textContent = name === "tools" ? "Tools ▲" : "Tools ▼";
    tabSlots.textContent = name === "slots" ? "Slots ▲" : "Slots ▼";
    if (name === "slots") updateStorageInfo();
  }
  function togglePanel(name) { showPanel(openPanel === name ? null : name); }

  /* ---------- Tool UI ---------- */
  function updateToolUI() {
    var i;
    for (i = 0; i < toolBtns.length; i++) {
      toolBtns[i].className = "tool" + (toolBtns[i].getAttribute("data-tool") === tool ? " on" : "");
    }
    for (i = 0; i < swatches.length; i++) {
      var sel = tool !== "eraser" && swatches[i].getAttribute("data-color") === color;
      swatches[i].className = "swatch" + (sel ? " selected" : "");
    }
    for (i = 0; i < presets.length; i++) {
      var on = parseInt(presets[i].getAttribute("data-size"), 10) === brush;
      presets[i].className = "preset" + (on ? " on" : "");
    }
    fillToggle.textContent = filled ? "Filled" : "Outline";
    fillToggle.className = filled ? "on" : "";
    fillToggle.disabled = !(tool === "rect" || tool === "oval" || tool === "triangle");
    dot.style.width = brush + "px";
    dot.style.height = brush + "px";
    dot.style.marginLeft = (-brush / 2) + "px";
    dot.style.marginTop = (-brush / 2) + "px";
    dot.style.background = tool === "eraser" ? "#ffffff" : color;
    sizeLabel.textContent = brush + " px";
  }

  var TOOL_NAMES = { pen: "Pen", eraser: "Eraser", line: "Line", rect: "Rectangle",
                     oval: "Oval", triangle: "Triangle", fill: "Fill: tap an area" };

  function setTool(t) {
    tool = t;
    updateToolUI();
    say(TOOL_NAMES[t] || t);
  }

  function setBrush(size) {
    brush = Math.max(2, Math.min(64, size));
    updateToolUI();
    say("Size " + brush + " px");
  }

  /* ---------- Slots: UI ---------- */
  function el(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  }

  function fmtDate(t) {
    if (!t) return "Imported";
    var d = new Date(t);
    if (isNaN(d.getTime())) return "Saved";
    var mm = d.getMinutes();
    var hh = d.getHours();
    return MONTHS[d.getMonth()] + " " + d.getDate() + ", " +
      (hh < 10 ? "0" : "") + hh + ":" + (mm < 10 ? "0" : "") + mm;
  }

  function buildSlot(n) {
    var cell = el("div", "slot");
    var card = el("div", "slotCard");
    var thumb = el("div", "thumb");
    var empty = el("div", "emptyText", "Empty");
    thumb.appendChild(empty);
    var name = el("div", "slotName", "Slot " + n);
    var date = el("div", "slotDate", "");
    var btns = el("div", "slotBtns clear");

    function cellWith(label, handler) {
      var c = el("div", "cell w33");
      var b = el("button", "", label);
      b.addEventListener("click", handler, false);
      c.appendChild(b);
      btns.appendChild(c);
      return b;
    }
    var save = cellWith("Save", function () { saveSlot(n); });
    var load = cellWith("Load", function () { loadSlot(n); });
    var del = cellWith("Delete", function () { deleteSlot(n); });

    card.appendChild(thumb);
    card.appendChild(name);
    card.appendChild(date);
    card.appendChild(btns);
    cell.appendChild(card);
    slotGrid.appendChild(cell);
    refs[n] = { thumb: thumb, empty: empty, date: date, save: save, load: load, del: del };
  }

  function updateSlot(n) {
    var r = refs[n];
    if (!r) return;
    var m = meta[n];
    if (m && m.thumb) {
      r.thumb.style.backgroundImage = "url(" + m.thumb + ")";
      r.empty.style.display = "none";
      r.date.textContent = fmtDate(m.t);
    } else {
      r.thumb.style.backgroundImage = "none";
      r.empty.style.display = "block";
      r.date.textContent = "Empty";
    }
    r.load.disabled = !m;
    r.del.disabled = !m;
    var armSave = armedKey === "save" + n;
    var armDel = armedKey === "del" + n;
    r.save.textContent = armSave ? "Overwrite?" : "Save";
    r.save.className = armSave ? "armed" : "";
    r.del.textContent = armDel ? "Sure?" : "Delete";
    r.del.className = armDel ? "armed" : "";
  }

  /* ---------- Slots: actions ---------- */
  function makeThumb(src, w, h) {
    var th = Math.max(1, Math.round(h * THUMB_W / w));
    var c = document.createElement("canvas");
    c.width = THUMB_W;
    c.height = th;
    var cx = c.getContext("2d");
    cx.fillStyle = "#ffffff";
    cx.fillRect(0, 0, THUMB_W, th);
    cx.drawImage(src, 0, 0, THUMB_W, th);
    var url = c.toDataURL("image/jpeg", 0.6);      /* thumbnails only need to be recognisable */
    if (url.indexOf("data:image/jpeg") !== 0) url = c.toDataURL("image/png");
    return url;
  }

  /* Returns { packed, raw } for one quality tier, or null. */
  function encodeCanvas(kind) {
    var url, c, cx;
    if (kind === "png") {
      url = canvas.toDataURL("image/png");
    } else if (kind === "jpeg") {
      url = canvas.toDataURL("image/jpeg", 0.75);
      if (url.indexOf("data:image/jpeg") !== 0) return null;
    } else {                                       /* "half": half width and height, last resort */
      c = document.createElement("canvas");
      c.width = Math.max(1, Math.round(canvas.width / 2));
      c.height = Math.max(1, Math.round(canvas.height / 2));
      cx = c.getContext("2d");
      cx.fillStyle = "#ffffff";
      cx.fillRect(0, 0, c.width, c.height);
      cx.drawImage(canvas, 0, 0, c.width, c.height);
      url = c.toDataURL("image/jpeg", 0.7);
      if (url.indexOf("data:image/jpeg") !== 0) url = c.toDataURL("image/png");
    }
    return { packed: packDataUrl(url), raw: url };
  }

  /* Store and read back to be sure the browser kept every character. */
  function storeVerified(key, enc) {
    if (enc.packed) {
      if (lsSet(key, enc.packed)) {
        if (lsGet(key) === enc.packed) return true;
        lsDel(key);                                /* browser mangled it: fall back to plain text */
      } else {
        return false;
      }
    }
    return lsSet(key, enc.raw);
  }

  function saveSlot(n) {
    if (busy) return;
    if (meta[n] && !confirmed("save" + n)) {
      say("Tap again to overwrite slot " + n);
      return;
    }
    disarm();
    busy = true;
    say("Saving slot " + n + "...");
    /* Let the status text paint before the slow encode. */
    setTimeout(function () {
      var thumb;
      try {
        thumb = makeThumb(canvas, canvas.width, canvas.height);
      } catch (e) {
        busy = false; say("Save failed: could not read canvas"); return;
      }

      var key = SLOT_PREFIX + n;
      var prevData = lsGet(key);
      var prevMeta = meta[n];
      function rollback() {
        if (prevData !== null) lsSet(key, prevData); else lsDel(key);
        if (prevMeta) meta[n] = prevMeta; else delete meta[n];
      }

      /* Free the slot's old copy first so an overwrite never needs old + new space at once. */
      if (prevData !== null) lsDel(key);

      /* Best quality first; only get lossy if it genuinely doesn't fit. */
      var tiers = ["png", "jpeg", "half"], used = "", need = 0, t, enc;
      for (t = 0; t < tiers.length && !used; t++) {
        enc = null;
        try { enc = encodeCanvas(tiers[t]); } catch (e3) { enc = null; }
        if (!enc) continue;
        if (!need) need = (enc.packed || enc.raw).length;
        if (storeVerified(key, enc)) used = tiers[t];
      }

      if (!used) {
        var free = probeFree();                    /* measured before rollback = space truly available */
        rollback();
        busy = false;
        say("Not enough space: needs ~" + kb(need) + ", only ~" + kb(free) + " free. Delete a slot.");
        updateStorageInfo();
        return;
      }

      meta[n] = { t: new Date().getTime(), w: canvas.width, h: canvas.height, thumb: thumb, q: used };
      if (!writeMeta()) {
        rollback();
        busy = false;
        say("Can't save slot info: " + (lastErr || "storage full") + ". Delete a slot.");
        updateStorageInfo();
        return;
      }
      updateSlot(n);
      updateStorageInfo();
      busy = false;
      if (used === "png") say("Saved to slot " + n);
      else if (used === "jpeg") say("Saved to slot " + n + " (compressed: storage is low)");
      else say("Saved to slot " + n + " (reduced size: storage is low)");
    }, 40);
  }

  function loadSlot(n) {
    if (busy) return;
    disarm();
    var data = lsGet(SLOT_PREFIX + n);
    if (!meta[n] || !data) {
      if (meta[n]) { delete meta[n]; writeMeta(); }   /* metadata without data: clean up */
      updateSlot(n);
      say("Slot " + n + " is empty");
      return;
    }
    var url = decodeSlot(data);
    if (!url) { say("Load failed: slot data is damaged"); return; }
    busy = true;
    say("Loading slot " + n + "...");
    var img = new Image();
    img.onload = function () {
      var iw = img.width, ih = img.height;
      var cw = canvas.width, ch = canvas.height;
      var s = Math.min(cw / iw, ch / ih);          /* also scales a reduced-size save back up */
      if (s > 0.98 && s < 1.02) s = 1;            /* same screen: exact 1:1 */
      var dw = iw * s, dh = ih * s;
      snapshot();                                  /* so Undo brings back what was there */
      ctx.fillStyle = "#ffffff";
      ctx.fillRect(0, 0, cw, ch);
      ctx.drawImage(img, (cw - dw) / 2, (ch - dh) / 2, dw, dh);
      busy = false;
      showPanel(null);
      say("Loaded slot " + n + " (Undo to go back)");
    };
    img.onerror = function () { busy = false; say("Load failed"); };
    img.src = url;
  }

  function deleteSlot(n) {
    if (busy || !meta[n]) return;
    if (!confirmed("del" + n)) { say("Tap Delete again to confirm"); return; }
    disarm();
    var oldMeta = meta[n];
    delete meta[n];
    lsDel(SLOT_PREFIX + n);
    if (!writeMeta()) { meta[n] = oldMeta; say("Delete failed"); updateSlot(n); return; }
    updateSlot(n);
    updateStorageInfo();
    say("Deleted slot " + n);
  }

  /* Move a drawing saved by the old single-save version into slot 1.
     It is MOVED (and packed), not copied, so it uses less space than before. */
  function migrateOldSave() {
    var old = lsGet(OLD_KEY);
    if (!old || meta[1] || lsGet(SLOT_PREFIX + 1)) return;
    var img = new Image();
    img.onload = function () {
      var thumb;
      try { thumb = makeThumb(img, img.width, img.height); } catch (e) { return; }
      var packed = packDataUrl(old) || old;
      lsDel(OLD_KEY);
      meta[1] = { t: 0, w: img.width, h: img.height, thumb: thumb };
      if (lsSet(SLOT_PREFIX + 1, packed) && writeMeta()) {
        updateSlot(1);
        updateStorageInfo();
      } else {                                     /* couldn't fit: put everything back as it was */
        delete meta[1];
        lsDel(SLOT_PREFIX + 1);
        lsSet(OLD_KEY, old);
      }
    };
    img.src = old;
  }

  /* Slots saved by v1.2 hold plain data URLs. Re-pack them once to free space. */
  function repackLegacySlots() {
    var n = 1;
    function next() {
      if (n > SLOT_COUNT) { updateStorageInfo(); return; }
      var key = SLOT_PREFIX + n;
      n++;
      var cur = meta[n - 1] ? lsGet(key) : null;
      if (cur && cur.indexOf("data:image/") === 0) {
        var p = packDataUrl(cur);
        if (p && p.length < cur.length) {
          if (!lsSet(key, p) || lsGet(key) !== p) lsSet(key, cur);   /* never lose a drawing */
        }
      }
      setTimeout(next, 30);
    }
    setTimeout(next, 600);
  }

  /* ---------- Wire up ---------- */
  function bind(id, fn) { $(id).addEventListener("click", fn, false); }

  tabTools.addEventListener("click", function () { togglePanel("tools"); }, false);
  tabSlots.addEventListener("click", function () { togglePanel("slots"); }, false);
  bind("closeMenu", function () { showPanel(null); });
  topUndo.addEventListener("click", undo, false);
  topRedo.addEventListener("click", redo, false);

  fillToggle.addEventListener("click", function () {
    filled = !filled;
    updateToolUI();
    say(filled ? "Shapes: filled" : "Shapes: outline");
  }, false);

  (function () {
    var i;
    for (i = 0; i < toolBtns.length; i++) {
      (function (b) {
        b.addEventListener("click", function () { setTool(b.getAttribute("data-tool")); }, false);
      })(toolBtns[i]);
    }
    for (i = 0; i < swatches.length; i++) {
      (function (b) {
        b.addEventListener("click", function () {
          color = b.getAttribute("data-color");
          if (tool === "eraser") tool = "pen";
          updateToolUI();
          say("Color selected");
        }, false);
      })(swatches[i]);
    }
    for (i = 0; i < presets.length; i++) {
      (function (b) {
        b.addEventListener("click", function () {
          setBrush(parseInt(b.getAttribute("data-size"), 10));
        }, false);
      })(presets[i]);
    }
  })();

  bind("smaller", function () { setBrush(brush - 2); });
  bind("bigger", function () { setBrush(brush + 2); });
  bind("clear", function () {
    snapshot();
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    say("Cleared (Undo to restore)");
  });

  /* Input is attached to the overlay, which sits on top of the canvas. */
  overlay.addEventListener("touchstart", onTouchStart, false);
  overlay.addEventListener("touchmove", onTouchMove, false);
  overlay.addEventListener("touchend", onTouchEnd, false);
  overlay.addEventListener("touchcancel", onTouchCancel, false);
  overlay.addEventListener("mousedown", onMouseDown, false);
  overlay.addEventListener("mousemove", onMouseMove, false);
  document.addEventListener("mouseup", onMouseUp, false);

  /* Stop the page from rubber-banding, but let the slots panel scroll if it ever overflows. */
  document.addEventListener("touchmove", function (e) {
    var t = e.target;
    while (t && t !== document.body) {
      if (t === menu) return;
      t = t.parentNode;
    }
    e.preventDefault();
  }, false);

  window.addEventListener("resize", updateLayout, false);
  window.addEventListener("orientationchange", updateLayout, false);

  /* ---------- Init ---------- */
  meta = readMeta();
  for (var n = 1; n <= SLOT_COUNT; n++) { buildSlot(n); }
  updateLayout();
  for (var k = 1; k <= SLOT_COUNT; k++) { updateSlot(k); }
  updateToolUI();
  updateUndoButtons();
  updateStorageInfo();
  showPanel(null);
  migrateOldSave();
  repackLegacySlots();
  say("Ready");

  /* Set the title bar to "KiDraw" once, as the very last startup step. No handlers, no timers,
     no popups: if the Kindle bridge is missing or throws, the app just carries on drawing. */
  try {
    var bridge = window.kindle || (window.top && window.top.kindle);
    bridge.messaging.sendMessage("com.lab126.chromebar", "configureChrome", {
      appId: "com.lab126.helpapp",
      topNavBar: {
        template: "title",
        title: "KiDraw",
        buttons: [ { id: "KPP_CLOSE", state: "enabled", handling: "system" } ]
      }
    });
  } catch (eTitle) { }
}());
