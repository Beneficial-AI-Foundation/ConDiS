#!/usr/bin/env bash
# Used by devcontainer.json in a GitHub codespace.
#
#   condis.sh download   fetch the program and the manual that the "Site and release" workflow
#                        publishes on the "latest" release
#   condis.sh start      start the program on port 8080, in the background
set -u

PROGRAM="$HOME/condis-studio"
MANUAL="$HOME/condis-docs"
REPO="https://github.com/Beneficial-AI-Foundation/ConDiS"
RELEASE="$REPO/releases/download/latest"

# --retry-all-errors: a release that is being replaced answers 404 for a moment.
fetch() {
  curl -fsSL --retry 5 --retry-delay 10 --retry-all-errors -o "$2" "$RELEASE/$1"
}

case "${1:-}" in
  download)
    if ! fetch condis-studio-linux-x86_64 "$PROGRAM"; then
      echo "ConDiS: the program could not be downloaded; it may not be published yet." \
        "Try again later with the command Codespaces: Rebuild Container." >&2
      exit 1
    fi
    chmod +x "$PROGRAM"
    # The manual is optional: without it the app runs and "Show proofs" says it is not here.
    rm -rf "$MANUAL"
    mkdir -p "$MANUAL"
    if fetch condis-docs.tar.gz "$MANUAL/docs.tar.gz"; then
      tar -xzf "$MANUAL/docs.tar.gz" -C "$MANUAL" && rm -f "$MANUAL/docs.tar.gz"
    else
      echo "ConDiS: the manual could not be downloaded; the app will run without it." >&2
    fi
    ;;
  start)
    if [ ! -x "$PROGRAM" ]; then
      echo "ConDiS: the program is not here, so nothing was started." >&2
      exit 1
    fi
    # The program serves the manual from the folder named by CONDIS_DOCS.
    if [ -d "$MANUAL/html-multi" ]; then
      export CONDIS_DOCS="$MANUAL/html-multi"
    fi
    # nohup, so that the program outlives the shell that runs this script.
    nohup "$PROGRAM" --port 8080 > /tmp/condis-studio.log 2>&1 &
    ;;
  *)
    echo "usage: condis.sh download|start" >&2
    exit 2
    ;;
esac
