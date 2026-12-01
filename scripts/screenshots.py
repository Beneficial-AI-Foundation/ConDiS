#!/usr/bin/env python3
"""Retake the screenshot that the README shows, from the app itself.

It starts a private copy of the program on a spare port, sets up Escrow with Timeout (two
authorities and a 24-hour wait) by sending the same requests the page sends, and captures the
Lock Secret page with headless Chrome into `assets/lock-secret.png`.

Run it after the page changes:

    lake build condis-studio
    python3 scripts/screenshots.py

Needs Google Chrome (set CHROME to its path if it is not in the usual place) and Pillow.
"""

import json
import os
import pathlib
import subprocess
import sys
import time
import urllib.request

from PIL import Image

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROGRAM = ROOT / ".lake" / "build" / "bin" / "condis-studio"
ASSETS = ROOT / "assets"
PORT = 8093
BASE = f"http://127.0.0.1:{PORT}"
CHROME = os.environ.get(
    "CHROME", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
WIDTH = 1280


def post(request: dict) -> str:
    """Send one request as the page would and return the page it gets back."""
    call = urllib.request.Request(
        BASE + "/api/ui/action", data=json.dumps(request).encode(),
        headers={"Content-Type": "application/json"})
    return urllib.request.urlopen(call, timeout=120).read().decode()


def capture(url: str, name: str, max_height: int) -> None:
    """Capture `url` at WIDTH pixels wide, then cut the empty page below the content."""
    target = ASSETS / name
    subprocess.run(
        [CHROME, "--headless=new", "--disable-gpu", "--hide-scrollbars",
         "--force-device-scale-factor=1", f"--window-size={WIDTH},{max_height}",
         "--virtual-time-budget=4000", f"--screenshot={target}", url],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    image = Image.open(target).convert("RGB")
    background = image.getpixel((2, image.height - 2))
    bottom = image.height
    while bottom > 1 and all(
            image.getpixel((x, bottom - 1)) == background for x in range(0, image.width, 8)):
        bottom -= 1
    height = min(image.height, bottom + 24)
    image.crop((0, 0, image.width, height)).save(target, optimize=True)
    print(f"wrote assets/{name} ({image.width}x{height})")


def main() -> None:
    if not PROGRAM.exists():
        sys.exit(f"{PROGRAM} is missing: run `lake build condis-studio` first")
    ASSETS.mkdir(exist_ok=True)
    server = subprocess.Popen(
        [str(PROGRAM), "--port", str(PORT)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        deadline = time.time() + 60
        while True:
            try:
                urllib.request.urlopen(BASE + "/", timeout=2)
                break
            except OSError:
                if time.time() > deadline:
                    sys.exit("the program did not start")
                time.sleep(0.3)

        post({"kind": "selectSavedPolicy", "policyId": "escrow_timeout"})
        post({"kind": "instActiveSigAuth", "path": "0.0", "oracleId": "pk1"})
        post({"kind": "instActiveSigAuth", "path": "0.1", "oracleId": "pk2"})
        post({"kind": "instActiveTime", "path": "1", "epoch": 86400})
        capture(BASE + "/", "lock-secret.png", 1400)
    finally:
        server.terminate()
        server.wait()


if __name__ == "__main__":
    main()
