#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec sh "$here/prepared_kernel_words.sh" --word "$@"
