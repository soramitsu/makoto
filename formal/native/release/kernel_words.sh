#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -IB "$here/prepared_kernel_words.py" --word "$@"
