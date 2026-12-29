#!/usr/bin/env bash
# Prove the remainder bound from the original source and its release bytes.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source "$here/scalar_sources/replay.sh"
setup_receipts "$@"
qualify_receipt bounds 'main::residue#s0.assert.1'
