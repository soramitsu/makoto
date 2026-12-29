#!/usr/bin/env bash
# Qualify direct scalar witnesses from fresh, independent releases.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source "$here/scalar_sources/replay.sh"
setup_receipts "$@"
qualify_receipt affine 'main::compare#s0.assert.1'
qualify_receipt guarded 'main::compare#s2.assert.1'
qualify_receipt product 'main::verify_product#s0.assert.1'
