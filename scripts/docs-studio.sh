#!/usr/bin/env bash
# Render the manual and launch Studio. Pass --render-only to build just the HTML.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build ConDiSDocs.Contents
lake env lean --run docs/Render.lean --output .lake/build/docs
if [[ "${1:-}" != "--render-only" ]]; then
  exec lake exe condis-studio "$@"
fi
