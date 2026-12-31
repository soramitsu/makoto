#!/usr/bin/env bash
# Compare the frames of the production interpreter with the frame model.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
exec bash "$here/host_call/run.sh" frames FrameSource \
    'Matched slots, single-index places and calls, and lifted a wrong bound.' "$@"
