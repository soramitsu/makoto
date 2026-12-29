#!/bin/sh
# The existing observer supplies raw stack cells and invokes Lean.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
exec "${PYTHON:-python3}" -IB "$here/composition.py" --literal-fixtures "$@"
