#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
exec sh "$here/heap_guards/run.sh" transient "$@"
