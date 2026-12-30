#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec bash "$here/frame_checks/replay.sh" open "$@"
