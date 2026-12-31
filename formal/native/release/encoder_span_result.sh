#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec bash "$here/span_writer_result.sh" --encoder "$@"
