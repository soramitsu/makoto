#!/usr/bin/env bash
# Compare the contiguous-rule guards with the checked Lean selector.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/runner/generate.sh"
source_dir="$root/crates/kamotsu/src/native_proof"
cp "$source_dir/linear4.rs" "$source_dir/linear4/contiguous.rs" "$tmp/"
"$NATIVE_PROOF_AUDIT" splice 0 > generated || { echo "Review the changed splice recognizer" >&2; exit 1; }
check_source SpliceSource
if [[ $mutations = 1 ]]; then
    "$NATIVE_PROOF_AUDIT" splice 1 || { echo "Splice mutation checks failed" >&2; exit 1; }
fi
