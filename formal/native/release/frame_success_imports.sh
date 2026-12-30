#!/bin/sh
# Rebuild the signed frame's Lean closure and retained SAT witnesses.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
exec bash "$here/entry_archive/frame.sh" "$@"
