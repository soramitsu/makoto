#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -IB "$here/frame_success_imports.py" --crc lane_tail "$@"
