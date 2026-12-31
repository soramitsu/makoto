#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec bash "$here/entry_archive/compose.sh" assign "$@"
