#!/usr/bin/env python3
"""
Colour ASCII / block video player - optimised for Termux (stdlib + ffmpeg only).

Install on Termux:
    pkg install python ffmpeg

Usage:
    python app.py video.mp4                     # sharp half-block mode, truecolour
    python app.py video.mp4 --style ascii       # classic ASCII characters
    python app.py video.mp4 --color 256         # for terminals without truecolour
    python app.py video.mp4 --color mono        # greyscale, smallest output
    python app.py video.mp4 --no-play --width 160   # only write the HTML file

Tip: pinch-zoom OUT in Termux (smaller font) to get more columns. More columns
= more detail = clearer text in the video.
"""

import sys
import json
import time
import base64
import shutil
import argparse
import subprocess
from array import array
from itertools import repeat
from operator import ne
from pathlib import Path

CHARS = b" .'`^,:;Il!i~+_-?][}{1)(|\\/tfjrxnuvczXYUJCLQ0OZmwqpdbkhao*#MW&8%B@$"

MAX_WIDTH = 200
DURATION = 30
TARGET_FPS = 30

KEY_INTERVAL = 60     # full redraw every N frames (also lets playback resync)
LAG_TOLERANCE = 2     # frames of lag tolerated before skipping to a keyframe

UPPER_HALF = "\u2580".encode("utf-8")   # top half block
CUBE = (0, 95, 135, 175, 215, 255)      # xterm 6x6x6 colour cube levels

SYNC_ON = b"\x1b[?2026h"                # synchronized output (ignored if unsupported)
SYNC_OFF = b"\x1b[?2026l"


# --------------------------------------------------------------------------
# Lookup tables - the per-pixel work is just list indexing
# --------------------------------------------------------------------------

def x5(v):
    """Expand a 5-bit value to 8 bits (31 -> 255)."""
    return (v << 3) | (v >> 2)


def build_char_table():
    top = len(CHARS) - 1
    return bytes(CHARS[(i * top + 127) // 255] for i in range(256))


def build_color_tables(mode):
    """(tr, tg, tb) with key = tr[r] + tg[g] + tb[b]; None for greyscale."""
    if mode == "true":      # 5 bits per channel = 32768 colours, no visible banding
        return (
            [(v >> 3) << 10 for v in range(256)],
            [(v >> 3) << 5 for v in range(256)],
            [v >> 3 for v in range(256)],
        )
    if mode == "256":
        q = [min(range(6), key=lambda i: abs(CUBE[i] - v)) for v in range(256)]
        return (
            [16 + 36 * q[v] for v in range(256)],
            [6 * q[v] for v in range(256)],
            [q[v] for v in range(256)],
        )
    return None


class ParamCache(dict):
    """colour key -> SGR parameter bytes, e.g. b'38;2;12;200;40' (built lazily)."""

    def __init__(self, mode, base):
        super().__init__()
        self.mode = mode
        self.base = base            # 38 = foreground, 48 = background

    def __missing__(self, key):
        base = self.base
        if key < 0:
            s = "39" if base == 38 else "49"      # terminal default colour
        elif self.mode == "256":
            s = f"{base};5;{key}"
        elif self.mode == "true":
            s = (f"{base};2;{x5((key >> 10) & 31)};"
                 f"{x5((key >> 5) & 31)};{x5(key & 31)}")
        else:
            v = x5(key & 31)
            s = f"{base};2;{v};{v};{v}"
        b = s.encode("ascii")
        self[key] = b
        return b


# --------------------------------------------------------------------------
# Video info / sizing
# --------------------------------------------------------------------------

def get_size(video):
    result = subprocess.run(
        [
            "ffprobe", "-v", "error",
            "-select_streams", "v:0",
            "-show_entries",
            "stream=width,height:stream_tags=rotate:stream_side_data=rotation",
            "-of", "json", video,
        ],
        capture_output=True, text=True, check=True,
    )

    streams = json.loads(result.stdout).get("streams")
    if not streams:
        raise ValueError("No video stream found")

    s = streams[0]
    width, height = int(s["width"]), int(s["height"])

    rotation = 0                       # phone videos are often stored rotated
    try:
        rotation = int(float(s.get("tags", {}).get("rotate", 0)))
    except (TypeError, ValueError):
        pass
    for item in s.get("side_data_list", []):
        if "rotation" in item:
            rotation = int(float(item["rotation"]))

    if abs(rotation) % 180 == 90:
        width, height = height, width

    return width, height


def fit_size(src_w, src_h, max_width, fit_terminal):
    """Size in terminal cells. Never wider than the terminal (wrapping = lag)."""
    out_w = min(max_width, src_w)
    rows = None

    if fit_terminal:
        cols, term_rows = shutil.get_terminal_size((80, 24))
        out_w = min(out_w, cols)
        rows = max(1, term_rows - 1)

    out_h = max(1, int(out_w * src_h / src_w * 0.5))   # a cell is ~2x taller than wide

    if rows is not None and out_h > rows:
        out_h = rows
        out_w = max(1, min(out_w, int(out_h * 2 * src_w / src_h)))

    return out_w, out_h


# --------------------------------------------------------------------------
# Frame encoding (only changed cells are redrawn)
# --------------------------------------------------------------------------

def encode_frame(rows, prev, w, h, fgp, bgp):
    """
    rows/prev: lists of rows, each row a list of (glyph, fg_key, bg_key) cells.
    prev=None -> full redraw (keyframe); otherwise only changed cells are sent.
    """
    parts = [SYNC_ON]
    fg = bg = None                     # terminal colour state is unknown per frame

    for y in range(h):
        row = rows[y]
        if prev is None:
            pr = None
        else:
            pr = prev[y]
            if row == pr:              # whole row unchanged - one C-speed compare
                continue

        pos = -1                       # cursor column after the last write
        for x in range(w):
            cell = row[x]
            if pr is not None and cell == pr[x]:
                continue

            if pos < 0:
                parts.append(b"\x1b[%d;%dH" % (y + 1, x + 1))
            elif x > pos:
                parts.append(b"\x1b[%dC" % (x - pos))

            glyph, f, b = cell
            if f != fg:
                if b != bg:
                    parts.append(b"\x1b[" + fgp[f] + b";" + bgp[b] + b"m")
                    bg = b
                else:
                    parts.append(b"\x1b[" + fgp[f] + b"m")
                fg = f
            elif b != bg:
                parts.append(b"\x1b[" + bgp[b] + b"m")
                bg = b

            parts.append(glyph)
            pos = x + 1

    parts.append(SYNC_OFF)
    return b"".join(parts)


def build_filter(fps, out_w, px_h, denoise, sharpen, saturation):
    vf = [
        f"fps={fps}",
        f"scale={out_w}:{px_h}:flags=lanczos+accurate_rnd+full_chroma_int",
    ]
    if denoise > 0:                    # temporal only: calms flicker, keeps text sharp
        vf.append(f"hqdn3d=0:0:{denoise}:{denoise}")
    if sharpen > 0:
        vf.append(f"unsharp=3:3:{sharpen}:3:3:0")
    vf.append(f"eq=contrast=1.05:saturation={saturation}")
    return ",".join(vf)


def preprocess(video, duration, fps, max_width, color, style,
               denoise, sharpen, saturation, keep_raw, fit_terminal):
    src_w, src_h = get_size(video)
    w, h = fit_size(src_w, src_h, max_width, fit_terminal)

    blocks = style == "blocks"
    px_h = h * 2 if blocks else h      # blocks: 2 pixels per cell vertically
    n_px = w * px_h
    frame_size = n_px * 3

    command = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-i", video]
    if duration and duration > 0:
        command += ["-t", str(duration)]
    command += [
        "-an", "-sn",
        "-vf", build_filter(fps, w, px_h, denoise, sharpen, saturation),
        "-f", "rawvideo", "-pix_fmt", "rgb24", "-",
    ]

    process = subprocess.Popen(
        command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        bufsize=frame_size * 8,
    )

    char_table = build_char_table()
    glyph_table = [bytes([c]) for c in char_table]
    tables = build_color_tables(color)
    fgp = ParamCache(color, 38)
    bgp = ParamCache(color, 48)
    need_lum = (not blocks) or tables is None

    frames, is_key, raw_frames = [], [], []
    prev = None
    n = 0

    try:
        while True:
            raw = process.stdout.read(frame_size)
            if len(raw) != frame_size:
                break

            r, g, b = raw[0::3], raw[1::3], raw[2::3]    # C-speed channel split

            if need_lum:
                lums = [(77 * R + 150 * G + 29 * B) >> 8 for R, G, B in zip(r, g, b)]

            if tables is None:                           # greyscale
                keys = [l >> 3 for l in lums]
            else:
                tr, tg, tb = tables
                keys = [tr[R] + tg[G] + tb[B] for R, G, B in zip(r, g, b)]

            if blocks:
                rows = [
                    list(zip(repeat(UPPER_HALF),
                             keys[2 * y * w:(2 * y + 1) * w],
                             keys[(2 * y + 1) * w:(2 * y + 2) * w]))
                    for y in range(h)
                ]
            else:
                glyphs = [glyph_table[l] for l in lums]
                rows = [
                    list(zip(glyphs[y * w:(y + 1) * w],
                             keys[y * w:(y + 1) * w],
                             repeat(-1)))
                    for y in range(h)
                ]

            if prev is None or n % KEY_INTERVAL == 0:
                key = True
            else:                                        # big change -> full redraw is cheaper
                changed = sum(sum(map(ne, a, c)) for a, c in zip(rows, prev))
                key = changed > 0.6 * w * h

            frames.append(encode_frame(rows, None if key else prev, w, h, fgp, bgp))
            is_key.append(key)
            prev = rows

            if keep_raw:
                packed = array("H", keys)
                if sys.byteorder == "big":
                    packed.byteswap()
                chars = "" if blocks else bytes([char_table[l] for l in lums]).decode("ascii")
                raw_frames.append((chars, packed.tobytes()))

            n += 1
            if n % 30 == 0:
                sys.stderr.write(f"\rPre-rendering... {n} frames")
                sys.stderr.flush()

    except KeyboardInterrupt:
        process.kill()
        raise
    finally:
        process.stdout.close()
        err = process.stderr.read().decode("utf-8", "replace").strip()
        process.stderr.close()
        process.wait()

    sys.stderr.write("\r" + " " * 40 + "\r")

    if not frames:
        raise ValueError("Video decoding failed" + (f": {err[:300]}" if err else ""))

    return {
        "fps": fps, "width": w, "height": h,
        "color": color, "style": style,
        "frames": frames, "keys": is_key, "raw": raw_frames,
    }


# --------------------------------------------------------------------------
# HTML export
# --------------------------------------------------------------------------

HTML_HEAD = """<!DOCTYPE html>
<html>
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>ASCII Video</title>
<style>
html,body{margin:0;height:100%;background:#080808}
body{display:flex;justify-content:center;align-items:center;overflow:hidden}
canvas{display:block;image-rendering:pixelated}
</style>
</head>
<body>
<canvas id="player"></canvas>
<script>
const FRAMES = [
"""

HTML_TAIL = """];
const W = __W__, H = __H__, FPS = __FPS__, MODE = "__MODE__", STYLE = "__STYLE__";
const canvas = document.getElementById("player");
const ctx = canvas.getContext("2d", {alpha: false});

// key -> RGB lookup, built once
const LUT = new Uint8Array(65536 * 3);
const x5 = v => (v << 3) | (v >> 2);
const CUBE = [0, 95, 135, 175, 215, 255];
for (let k = 0; k < 65536; k++) {
    let r = 255, g = 255, b = 255;
    if (MODE === "256") {
        const n = k - 16;
        if (n >= 0 && n < 216) { r = CUBE[(n / 36) | 0]; g = CUBE[((n / 6) | 0) % 6]; b = CUBE[n % 6]; }
    } else if (MODE === "true") {
        r = x5((k >> 10) & 31); g = x5((k >> 5) & 31); b = x5(k & 31);
    } else {
        r = g = b = x5(k & 31);
    }
    LUT[k * 3] = r; LUT[k * 3 + 1] = g; LUT[k * 3 + 2] = b;
}

const decoded = new Array(FRAMES.length);
function getFrame(i) {                       // decode each frame once, lazily
    let f = decoded[i];
    if (!f) {
        const bin = atob(FRAMES[i][1]);
        const bytes = new Uint8Array(bin.length);
        for (let j = 0; j < bin.length; j++) bytes[j] = bin.charCodeAt(j);
        f = decoded[i] = {chars: FRAMES[i][0], keys: new Uint16Array(bytes.buffer)};
    }
    return f;
}

let drawFrame;

if (STYLE === "blocks") {
    // every cell = 2 pixels: draw real pixels, let the browser scale them up
    canvas.width = W; canvas.height = H * 2;
    const img = ctx.createImageData(W, H * 2), data = img.data;
    drawFrame = f => {
        const keys = f.keys;
        for (let i = 0, j = 0; i < keys.length; i++, j += 4) {
            const k = keys[i] * 3;
            data[j] = LUT[k]; data[j + 1] = LUT[k + 1]; data[j + 2] = LUT[k + 2]; data[j + 3] = 255;
        }
        ctx.putImageData(img, 0, 0);
    };
    const fit = () => {
        const ar = W / (2 * H);
        let cw = innerWidth, ch = cw / ar;
        if (ch > innerHeight) { ch = innerHeight; cw = ch * ar; }
        canvas.style.width = cw + "px"; canvas.style.height = ch + "px";
    };
    addEventListener("resize", fit); fit();
} else {
    const FONT_PX = 14, FONT = FONT_PX + "px monospace";
    ctx.font = FONT;
    const cellW = ctx.measureText("M").width, cellH = Math.ceil(FONT_PX * 1.15);
    canvas.width = Math.ceil(W * cellW); canvas.height = H * cellH;
    canvas.style.imageRendering = "auto";
    canvas.style.maxWidth = "100vw"; canvas.style.maxHeight = "100vh";
    ctx.font = FONT;                         // resizing a canvas resets its state
    ctx.textBaseline = "top";
    const css = k => `rgb(${LUT[k * 3]},${LUT[k * 3 + 1]},${LUT[k * 3 + 2]})`;
    const cache = new Map();
    const color = k => { let c = cache.get(k); if (c === undefined) { c = css(k); cache.set(k, c); } return c; };
    drawFrame = f => {                       // one fillText per colour run
        ctx.fillStyle = "#080808";
        ctx.fillRect(0, 0, canvas.width, canvas.height);
        for (let y = 0; y < H; y++) {
            const row = y * W;
            let start = 0, cur = f.keys[row];
            for (let x = 1; x <= W; x++) {
                const k = x < W ? f.keys[row + x] : -1;
                if (k !== cur) {
                    const run = f.chars.substring(row + start, row + x);
                    if (run.trim() !== "") { ctx.fillStyle = color(cur); ctx.fillText(run, start * cellW, y * cellH); }
                    start = x; cur = k;
                }
            }
        }
    };
}

const frameMs = 1000 / FPS;
let t0 = null, lastIdx = -1;
function tick(ts) {                          // clock-based: drops frames, never drifts
    if (t0 === null) t0 = ts;
    const idx = Math.floor((ts - t0) / frameMs) % FRAMES.length;
    if (idx !== lastIdx) { drawFrame(getFrame(idx)); lastIdx = idx; }
    requestAnimationFrame(tick);
}
requestAnimationFrame(tick);
</script>
</body>
</html>
"""


def export_html(meta, filename):
    raw = meta["raw"]

    with open(filename, "w", encoding="utf-8") as html:
        html.write(HTML_HEAD)

        last = len(raw) - 1
        for i, (chars, packed) in enumerate(raw):
            entry = [chars, base64.b64encode(packed).decode("ascii")]
            html.write(json.dumps(entry) + ("," if i != last else "") + "\n")

        html.write(
            HTML_TAIL
            .replace("__W__", str(meta["width"]))
            .replace("__H__", str(meta["height"]))
            .replace("__FPS__", str(meta["fps"]))
            .replace("__MODE__", meta["color"])
            .replace("__STYLE__", meta["style"])
        )


# --------------------------------------------------------------------------
# Terminal playback
# --------------------------------------------------------------------------

def play(meta):
    frames = meta["frames"]
    keys = meta["keys"]
    fps = meta["fps"]
    count = len(frames)
    frame_time = 1.0 / fps

    # next_key[i] = index of the first keyframe at or after frame i
    next_key = [count] * (count + 1)
    for i in range(count - 1, -1, -1):
        next_key[i] = i if keys[i] else next_key[i + 1]

    out = sys.stdout.buffer
    perf = time.perf_counter
    shown = dropped = 0
    elapsed = 0.0

    out.write(b"\x1b[?1049h\x1b[?25l\x1b[0m\x1b[2J")   # alt screen, hide cursor, clear
    out.flush()

    start = perf()
    try:
        t0 = start
        i = 0

        while i < count:
            now = perf()
            due = int((now - t0) * fps)

            if due >= count:
                break

            if due > i:
                if due - i > LAG_TOLERANCE:
                    j = next_key[due]            # far behind: jump to the next keyframe
                    if j < count:
                        dropped += j - i
                        i = j
                        t0 = now - j * frame_time
                # small lag: just show the next frame immediately to catch up
            elif due < i:
                time.sleep(max(0.0, t0 + i * frame_time - now))

            out.write(frames[i])
            out.flush()
            shown += 1
            i += 1

        elapsed = perf() - start

    except KeyboardInterrupt:
        elapsed = perf() - start

    finally:
        out.write(b"\x1b[0m\x1b[?25h\x1b[?1049l")
        out.flush()

    if elapsed > 0:
        avg_kb = sum(map(len, frames)) / count / 1024
        print(
            f"Played {shown} frames, dropped {dropped}, "
            f"average {shown / elapsed:.1f} fps (target {fps}) | "
            f"{avg_kb:.1f} KB/frame"
        )


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def main():
    p = argparse.ArgumentParser(description="Colour ASCII / block video player")
    p.add_argument("video", nargs="?", default="input.mp4")
    p.add_argument("--duration", type=int, default=DURATION,
                   help="seconds to convert (0 = whole video)")
    p.add_argument("--fps", type=int, default=TARGET_FPS, help="playback fps (default 30)")
    p.add_argument("--width", type=int, default=MAX_WIDTH,
                   help="max columns; also capped to the terminal width")
    p.add_argument("--style", choices=["blocks", "ascii"], default="blocks",
                   help="blocks = sharpest (default), ascii = character art")
    p.add_argument("--color", choices=["true", "256", "mono"], default="true",
                   help="true = best colour (default), 256 = compatibility, mono = greyscale")
    p.add_argument("--sharpen", type=float, default=0.8,
                   help="edge sharpening, helps text (0 = off, default 0.8)")
    p.add_argument("--saturation", type=float, default=1.15,
                   help="colour boost (default 1.15)")
    p.add_argument("--denoise", type=int, default=3,
                   help="temporal denoise against flicker (0 = off, default 3)")
    p.add_argument("--export", default="ascii_video.html")
    p.add_argument("--no-export", action="store_true")
    p.add_argument("--no-play", action="store_true",
                   help="only export HTML, do not play in the terminal")
    args = p.parse_args()

    try:
        for tool in ("ffmpeg", "ffprobe"):
            if shutil.which(tool) is None:
                raise ValueError(f"{tool} not found - run: pkg install ffmpeg")

        if not Path(args.video).is_file():
            raise ValueError("Input video not found")
        if args.fps < 1:
            raise ValueError("--fps must be at least 1")
        if args.no_play and args.no_export:
            raise ValueError("Nothing to do: --no-play and --no-export together")

        meta = preprocess(
            args.video, args.duration, args.fps, args.width,
            args.color, args.style, args.denoise, args.sharpen, args.saturation,
            keep_raw=not args.no_export,
            fit_terminal=not args.no_play,
        )

        if not args.no_export:
            export_html(meta, args.export)
            print(f"Saved {args.export}")

        if not args.no_play:
            play(meta)

    except KeyboardInterrupt:
        pass

    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
