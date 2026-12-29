#!/usr/bin/env bash
# Bind both prepared Copy claims to the released field-slice receipts.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source "$here/scalar_sources/slice.sh"
setup_slices field "$@"
release_slices
for side in 0 1; do
    select_obligation "$((8+side))"
    part=$work/field-$side
    mkdir -p "$part/MakotoPkg"
    (
        cd "$dir"
        unset MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
        export MAKOTO_AUDIT_PACKAGE=$package MAKOTO_AUDIT_GOAL=$goal
        export MAKOTO_AUDIT_EVIDENCE=$evidence MAKOTO_AUDIT_TRACE=$dir/trace$side.json
        env PATH="$work/empty" ELAN_HOME="$work/absent" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1 \
            "$work/test-harness" --ignored --exact native_proof::audit::export
    )
    cp "$dir/trace$side.json" "$part/trace.json"
    n=$("$DAG_REPLAY" stage "$part" "$goal" direct)
    [[ $n == 2 ]] || exit 1
    if [[ $side == 0 ]]; then
        pinned_kernel "$part/frame"
    else
        cmp "$work/field-0/frame" "$part/frame"
    fi
    for i in 0 1; do "$KERNEL_CASES" matrix "$part/rows-$i" > "$part/call-$i"; done
    "$SCALAR_SOURCES" --field-slice "$dir/inventory.json" "$archive" "$bundle" "$dir/ids.json" \
        "$templates/Field.lean.in" "$dir/definitions.txt" "$part" "$side" > "$dir/Field$side.lean"
    echo "Observed $goal, $hash, $bytes canonical bytes, evidence $address."
done
replay_slices Field0 Field1
echo 'Both original Copy claims checked from four direct branches and their canonical receipts.'
echo "Rejected changed IDs, appended bytes and exchanging the two fields' branch matrices."
