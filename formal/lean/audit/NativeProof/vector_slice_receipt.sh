#!/usr/bin/env bash
# Bind the nonempty vector window to the three original endpoint facts.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source "$here/scalar_sources/slice.sh"
setup_slices vector "$@"
"$SCALAR_SOURCES" --bounds-routing "$root/crates/kamotsu/src/native_proof/mod.rs" "$templates/Bounds.rs.in"
release_slices
select_obligation 16
"$runner" --core > "$work/frame"
pinned_kernel "$work/frame"
"$SCALAR_SOURCES" --vector-slice "$dir/inventory.json" "$archive" "$bundle" "$dir/ids.json" \
    "$templates/Vector.lean.in" > "$dir/VectorReceipt.lean"
replay_slices VectorReceipt
echo "Verified $goal, original goal $hash, $bytes bytes, evidence $address."
echo 'H3, H10 and H12 imply all three bounds. Rejected missing length, empty slice, wrong ID and changed bytes.'
