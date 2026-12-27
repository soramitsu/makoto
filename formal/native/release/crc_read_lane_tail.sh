#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -IB "$here/crc_read_entry.py" --phase lane_tail "$@"
