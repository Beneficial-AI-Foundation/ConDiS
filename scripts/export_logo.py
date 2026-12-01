#!/usr/bin/env python3
"""Write the ConDiS wordmark as standalone SVG files for the README.

The logo has one source: `brandLogoSvg` in `ConDiS/UI/RenderSVG.lean`, an inline SVG that takes
its colours from the page around it. This script copies that drawing and puts fixed colours in
their place, once with dark ink (for light pages) and once with light ink (for dark pages).

Run it from anywhere after the header logo changes:

    python3 scripts/export_logo.py
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCE = ROOT / "ConDiS" / "UI" / "RenderSVG.lean"
OUT_DIR = ROOT / "assets"

# Colours per file: (letters, construction lines, check mark).
INKS = {
    "light": ("#0f172a", "#475569", "#059669"),
    "dark": ("#e2e8f0", "#94a3b8", "#34d399"),
}

# What the inline logo says, and what a standalone file says instead.
PAGE_LETTERS = 'stroke="currentColor"'
PAGE_LINES = 'style="stroke:var(--text-2)"'
PAGE_CHECK = 'style="stroke:var(--ok)"'
PAGE_CLASS = 'class="brand-logo" '


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    found = re.search(r'def brandLogoSvg : String := r#"(<svg.*?</svg>)"#', text, re.S)
    if not found:
        sys.exit(f"brandLogoSvg not found in {SOURCE}")
    inline = "\n".join(line.strip() for line in found.group(1).splitlines())
    for piece in (PAGE_LETTERS, PAGE_LINES, PAGE_CHECK, PAGE_CLASS):
        if inline.count(piece) != 1:
            sys.exit(f"expected exactly one {piece!r} in brandLogoSvg; the logo's markup changed")
    view = re.search(r'viewBox="\S+ \S+ (\S+) (\S+)"', inline)
    if not view:
        sys.exit("brandLogoSvg has no viewBox")
    size = f'width="{view.group(1)}" height="{view.group(2)}" '

    OUT_DIR.mkdir(exist_ok=True)
    for name, (letters, lines, check) in INKS.items():
        svg = (
            inline.replace(PAGE_CLASS, 'xmlns="http://www.w3.org/2000/svg" ' + size)
            .replace(PAGE_LETTERS, f'stroke="{letters}"')
            .replace(PAGE_LINES, f'stroke="{lines}"')
            .replace(PAGE_CHECK, f'stroke="{check}"')
        )
        target = OUT_DIR / f"logo-{name}.svg"
        target.write_text(svg + "\n", encoding="utf-8")
        print(f"wrote {target.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
