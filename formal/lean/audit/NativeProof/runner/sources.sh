#!/usr/bin/env bash
# The runner checks the selected Rust items against independently reviewed
# tokens, reconstructs the condition or choices and verifies the Lean lift.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
usage() {
    echo "usage: lowering.sh {scoped_render|vector_slice|field_slice|intern_cases} [--mutations]"
    exit "$1"
}
key=$1
mutations=0
case "$#" in
    1) ;;
    2) case "$2" in
        --mutations) mutations=1 ;;
        -h|--help) usage 0 ;;
        *) usage 2 >&2 ;;
    esac ;;
    *) usage 2 >&2 ;;
esac
. "$here/runner/build.sh"
ukehi=$root/crates/ukehi/src
native=$root/crates/kamotsu/src/native_proof
if [[ $key != intern_cases ]]; then
    cp "$ukehi/term.rs" "$here/runner/$key.tsv" "$tmp/"
fi
cd "$tmp"
case "$key" in
    intern_cases)
        cp "$native/lower.rs" .
        compile_insert() {
            "$NATIVE_PROOF_AUDIT" intern_cases "$1" > insert.rs
            MAKOTO_INTERN_METHOD="$tmp/insert.rs" rustc --edition=2024 -Dwarnings \
                "$here/intern_cases.rs" -o intern-check
        }
        reject_insert() {
            compile_insert "$1"
            if ./intern-check >log 2>err || ! grep -Fq "$3" err; then
                cat err >&2
                echo "Expected oracle rejection for $2" >&2
                exit 1
            fi
            echo "Compiled control rejected: $2"
        }
        compile_insert 0
        ./intern-check
        if (( mutations )); then
            reject_insert 1 "cache hit" "returned ID at operation"
            reject_insert 2 "wrong append" "node at ID"
            reject_insert 3 "wrong cache ID" "cache at ID"
            reject_insert 4 "wrong keep" "returned ID at operation"
        fi ;;
    scoped_render)
        cp "$ukehi/render.rs" "$here/runner/renderer.txt" "$here/ScopedRender.lean" .
        "$NATIVE_PROOF_AUDIT" scoped_render 0 > 0.lean
        if (( mutations )); then
            for i in 1 2 3 4; do
                "$NATIVE_PROOF_AUDIT" scoped_render "$i" > "$i.lean"
            done
            bash "$here/run_mutations.sh" "$tmp" ScopedRenderControl.lean \
                ScopedRenderControl ScopedRenderControl
        fi
        echo "Checked ordinary substitution and recursive let emission against the Ukehi renderer." ;;
    vector_slice|field_slice)
        cp "$native/linear4.rs" "$native/linear4/$key.rs" "$here/runner/constructors.txt" \
            "$here/runner/$key.txt" .
        if [[ $key == vector_slice ]]; then
            cp "$here/VectorSlice.lean" .
        else
            cp "$ukehi/unfold.rs" "$ukehi/datatype.rs" "$here/FieldSlice.lean" .
        fi
        "$NATIVE_PROOF_AUDIT" "$key" "$mutations" ;;
    *) usage 2 >&2 ;;
esac
