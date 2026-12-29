#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec sh "$here/utf8_result.sh" --assign "$@"
