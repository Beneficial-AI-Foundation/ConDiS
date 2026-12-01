#!/usr/bin/env bash
# Render the manual and start the app. Pass --render-only to build just the HTML.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build ConDiSDocs.Contents
# The renderer adds pages and never removes one: start from an empty folder, so that a renamed
# section does not leave its old page behind.
rm -rf .lake/build/docs
lake env lean --run docs/Render.lean --output .lake/build/docs
if [[ "${1:-}" != "--render-only" ]]; then
  exec lake exe condis-studio "$@"
fi
