#!/bin/sh
# The adapters call the production image reader, lifts and Lean checker.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -IB "$here/controls/replay.py" "$@"
