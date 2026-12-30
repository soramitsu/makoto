#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
exec bash "$here/fixture_progress/check.sh" literal "$@"
