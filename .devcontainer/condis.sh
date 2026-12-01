#!/usr/bin/env bash
# Used by devcontainer.json in a GitHub codespace.
#
#   condis.sh download   fetch the program and the manual that the "Site and release" workflow
#                        publishes on the "latest" release
#   condis.sh start      start the program on port 8080, in the background, unless it is
#                        already running; then print its address
set -u

PROGRAM="$HOME/condis-studio"
MANUAL="$HOME/condis-docs"
PORT=8080
LOG=/tmp/condis-studio.log
REPO="https://github.com/Beneficial-AI-Foundation/ConDiS"
RELEASE="$REPO/releases/download/latest"

# --retry-all-errors: a release that is being replaced answers 404 for a moment.
fetch() {
  curl -fsSL --retry 5 --retry-delay 10 --retry-all-errors -o "$2" "$RELEASE/$1"
}

# Succeeds when something accepts connections on the port. It sends no request, so it changes
# nothing in the app.
listening() {
  (exec 3<> "/dev/tcp/127.0.0.1/$PORT") 2> /dev/null
}

case "${1:-}" in
  download)
    if ! fetch condis-studio-linux-x86_64 "$PROGRAM"; then
      echo "ConDiS: the program could not be downloaded; it may not be published yet." \
        "Try again later with the command Codespaces: Rebuild Container." >&2
      exit 1
    fi
    chmod +x "$PROGRAM"
    # The manual is optional: without it the app runs and "Show specs" says it is not here.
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
    if ! listening; then
      # The program serves the manual from the folder named by CONDIS_DOCS.
      if [ -d "$MANUAL/html-multi" ]; then
        export CONDIS_DOCS="$MANUAL/html-multi"
      fi
      # nohup, and setsid where there is one, so that the program outlives the terminal that
      # runs this script.
      DETACH=""
      if command -v setsid > /dev/null 2>&1; then
        DETACH="setsid"
      fi
      $DETACH nohup "$PROGRAM" --port "$PORT" > "$LOG" 2>&1 < /dev/null &
      # Wait for it to accept connections, for 30 seconds at most.
      for _ in $(seq 1 60); do
        if listening; then
          break
        fi
        sleep 0.5
      done
    fi
    if ! listening; then
      echo "ConDiS: the program did not start. Its output is in $LOG." >&2
      exit 1
    fi
    # GitHub's documentation: a codespace forwards a port when terminal output contains its
    # localhost address. devcontainer.json asks for the preview to open when that happens.
    echo "ConDiS is running: http://127.0.0.1:$PORT"
    ;;
  *)
    echo "usage: condis.sh download|start" >&2
    exit 2
    ;;
esac
