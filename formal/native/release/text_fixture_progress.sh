#!/bin/sh
# Feed symbolic observations into the Text loan and progress generators.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
exec "${PYTHON:-python3}" -IB "$here/composition.py" --text-fixtures "$@"
