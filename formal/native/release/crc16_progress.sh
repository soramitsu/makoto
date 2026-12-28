#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -IB "$here/crc64_progress.py" --prefix "$@"
