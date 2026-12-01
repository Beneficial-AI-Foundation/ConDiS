#!/usr/bin/env bash
# Used by devcontainer.json in a GitHub codespace.
#
#   condis.sh download   fetch the program that the "Site and release" workflow publishes on the
#                        "latest" release
#   condis.sh start      start it on port 8080, in the background
set -u

PROGRAM="$HOME/condis-studio"
REPO="https://github.com/Beneficial-AI-Foundation/ConDiS"
URL="$REPO/releases/download/latest/condis-studio-linux-x86_64"

case "${1:-}" in
  download)
    # --retry-all-errors: a release that is being replaced answers 404 for a moment.
    if ! curl -fsSL --retry 5 --retry-delay 10 --retry-all-errors -o "$PROGRAM" "$URL"; then
      echo "ConDiS: the program could not be downloaded; it may not be published yet." \
        "Try again later with the command Codespaces: Rebuild Container." >&2
      exit 1
    fi
    chmod +x "$PROGRAM"
    ;;
  start)
    if [ ! -x "$PROGRAM" ]; then
      echo "ConDiS: the program is not here, so nothing was started." >&2
      exit 1
    fi
    # nohup, so that the program outlives the shell that runs this script.
    nohup "$PROGRAM" --port 8080 > /tmp/condis-studio.log 2>&1 &
    ;;
  *)
    echo "usage: condis.sh download|start" >&2
    exit 2
    ;;
esac
