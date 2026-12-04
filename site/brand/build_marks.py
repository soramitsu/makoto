#!/usr/bin/env python3
"""Generate the Makoto and Kamotsu marks as standalone SVG files.

The kanji outlines come from Harano Aji Mincho Heavy (SIL Open Font License 1.1,
shipped with TeX Live), extracted with `glyphs.swift` into `glyphs.json`. The SVGs
contain only path data, so they render the same everywhere with no font installed.

    python3 site/brand/build_marks.py

writes the files listed in OUTPUTS next to this script and copies the site icons
into each site's directory.
"""
from __future__ import annotations

import json
import re
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITE = HERE.parent

# Brand colours (see brand/index.html).
HI = "#C8161D"      # 猩々緋 shojohi scarlet: the Makoto banner
ASAGI = "#00A0B0"   # 浅葱 asagi: the Kamotsu haori
SUMI = "#16130F"    # 墨 ink
WHITE = "#FFFFFF"

NUM = re.compile(r"-?\d+(?:\.\d+)?")


CMD = re.compile(r"([MLQCZ])([^MLQCZ]*)")


def bbox(d: str) -> tuple[float, float, float, float]:
    """Tight bounding box of absolute M/L/Q/C/Z path data, sampling each curve
    (control points can lie far outside the outline)."""
    xs, ys = [], []
    cur = (0.0, 0.0)
    for op, args in CMD.findall(d):
        v = [float(n) for n in NUM.findall(args)]
        pts = list(zip(v[0::2], v[1::2]))
        if op in "ML":
            cur = pts[0]
            xs.append(cur[0]); ys.append(cur[1])
        elif op == "Q":
            (x1, y1), (x2, y2) = pts
            x0, y0 = cur
            for i in range(101):
                t = i / 100; u = 1 - t
                xs.append(u * u * x0 + 2 * u * t * x1 + t * t * x2)
                ys.append(u * u * y0 + 2 * u * t * y1 + t * t * y2)
            cur = (x2, y2)
        elif op == "C":
            (x1, y1), (x2, y2), (x3, y3) = pts
            x0, y0 = cur
            for i in range(101):
                t = i / 100; u = 1 - t
                xs.append(u**3 * x0 + 3 * u * u * t * x1 + 3 * u * t * t * x2 + t**3 * x3)
                ys.append(u**3 * y0 + 3 * u * u * t * y1 + 3 * u * t * t * y2 + t**3 * y3)
            cur = (x3, y3)
    return min(xs), min(ys), max(xs), max(ys)


def transform(d: str, sx: float, tx: float, ty: float) -> str:
    """Scale uniformly by sx and translate; returns rounded path data."""
    out, i = [], 0
    nums = NUM.findall(d)
    pieces = NUM.split(d)
    for k, n in enumerate(nums):
        out.append(pieces[k])
        v = float(n) * sx + (tx if k % 2 == 0 else ty)
        out.append(f"{v:.2f}".rstrip("0").rstrip("."))
    out.append(pieces[-1])
    return "".join(out)


def glyph(char: str) -> str:
    data = json.loads((HERE / "glyphs.json").read_text())
    for g in data["glyphs"]:
        if g["char"] == char:
            # glyphs.json positions every glyph on one line; normalise to the origin.
            x0, y0, x1, y1 = bbox(g["d"])
            return transform(g["d"], 1, -x0, -y0), x1 - x0, y1 - y0
    raise KeyError(char)


def dandara(size: int, y_peak: float, y_base: float, teeth: int, colour: str) -> str:
    """The Shinsengumi sawtooth: white mountains rising from a white hem."""
    w = size / teeth
    pts = [f"0,{size}", f"0,{y_base}"]
    for i in range(teeth):
        pts += [f"{i * w + w / 2:.2f},{y_peak}", f"{(i + 1) * w:.2f},{y_base}"]
    pts.append(f"{size},{size}")
    return f'<polygon fill="{colour}" points="{" ".join(pts)}"/>'


def mark(char: str, field: str, ink: str = WHITE, *, radius: int = 0, size: int = 512,
         glyph_h: float = 318, centre_y: float = 214, teeth: int = 8,
         y_peak: float = 404, y_base: float = 452, title: str = "") -> str:
    d, gw, gh = glyph(char)
    s = glyph_h / gh
    tx = (size - gw * s) / 2
    ty = centre_y - gh * s / 2
    path = transform(d, s, tx, ty)
    clip = ""
    body = (
        f'<rect width="{size}" height="{size}" fill="{field}"/>'
        f'<path fill="{ink}" d="{path}"/>'
        + dandara(size, y_peak, y_base, teeth, ink)
    )
    if radius:
        clip = f'<clipPath id="r"><rect width="{size}" height="{size}" rx="{radius}"/></clipPath>'
        body = f'<g clip-path="url(#r)">{body}</g>'
    t = f"<title>{title}</title>" if title else ""
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {size} {size}" role="img"'
        f' aria-label="{title}">{t}{clip and "<defs>" + clip + "</defs>"}{body}</svg>\n'
    )


def glyph_only(char: str, colour: str, title: str) -> str:
    """The bare character, for watermarks and one-colour printing."""
    d, gw, gh = glyph(char)
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {gw:.0f} {gh:.0f}" role="img"'
        f' aria-label="{title}"><title>{title}</title><path fill="{colour}" d="{d}"/></svg>\n'
    )


OUTPUTS = {
    "makoto-mark.svg": lambda: mark("誠", HI, title="Makoto"),
    "makoto-mark-rounded.svg": lambda: mark("誠", HI, radius=96, title="Makoto"),
    "makoto-mark-ink.svg": lambda: mark("誠", SUMI, title="Makoto"),
    "makoto-glyph.svg": lambda: glyph_only("誠", SUMI, "誠"),
    "makoto-glyph-white.svg": lambda: glyph_only("誠", WHITE, "誠"),
    "kamotsu-mark.svg": lambda: mark("貨", ASAGI, title="Kamotsu"),
    "kamotsu-mark-rounded.svg": lambda: mark("貨", ASAGI, radius=96, title="Kamotsu"),
    "kamotsu-mark-ink.svg": lambda: mark("貨", SUMI, title="Kamotsu"),
    "kamotsu-glyph.svg": lambda: glyph_only("貨", SUMI, "貨"),
    "kamotsu-glyph-white.svg": lambda: glyph_only("貨", WHITE, "貨"),
}

# Files each site serves, by directory relative to site/.
COPIES = {
    "makoto-lang.org/assets": ["makoto-mark.svg", "makoto-mark-rounded.svg", "makoto-glyph-white.svg", "kamotsu-mark.svg"],
    "kamotsu.io/assets": ["kamotsu-mark.svg", "kamotsu-mark-rounded.svg", "kamotsu-glyph-white.svg", "makoto-mark.svg"],
    # The brand sheet at makoto-lang.org/brand/ offers every mark for download.
    "makoto-lang.org/brand": list(OUTPUTS),
}


def main() -> None:
    for name, make in OUTPUTS.items():
        (HERE / name).write_text(make())
        print("wrote", name)
    for where, names in COPIES.items():
        dest = SITE / where
        dest.mkdir(parents=True, exist_ok=True)
        for n in names:
            shutil.copyfile(HERE / n, dest / n)
        print("copied icons to", dest.relative_to(SITE))


if __name__ == "__main__":
    main()
