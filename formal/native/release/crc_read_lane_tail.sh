#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec bash "$here/crc_schedule/replay.sh" lane_tail "$@"
