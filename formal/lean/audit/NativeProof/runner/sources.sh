#!/usr/bin/env bash
# The runner compares the text of the selected production functions with
# reviewed digests, lifts the claim of a slice rule or the choices of the let
# renderer from it and compares them with the Lean model.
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
# The interning check runs the lowerer and reads no text with the runner.
if [[ $key == intern_cases ]]; then NATIVE_PROOF_AUDIT=none; fi
. "$here/runner/build.sh"
native=$root/toolchain/nativeproof
obligations=$root/toolchain/obligations
if [[ $key != intern_cases ]]; then
    cp "$here/runner/reviewed.tsv" "$obligations/ob_term.mkt" "$tmp/"
fi
cd "$tmp"
case "$key" in
    intern_cases)
        work=$tmp
        . "$here/production/tools.sh"
        lowerer=$root/toolchain/nativeproof/np_lower.mkt
        : > none
        compile_insert() {
            rm -f "$tmp/intern-check"
            production_visitors "$tmp/intern-check" 1 probe_visitors visitors probes
        }
        reject_insert() {
            production_change "$lowerer" "$1" "$2" > lower_0.mkt
            compile_insert
            if ./intern-check interning none >log 2>err || ! grep -Fq "$4" err; then
                cat err >&2
                echo "Expected oracle rejection for $3" >&2
                exit 1
            fi
            echo "Compiled control rejected: $3"
        }
        cp "$lowerer" lower_0.mkt
        compile_insert
        ./intern-check interning none
        if (( mutations )); then
            reject_insert 'if same_formula(&s,id-1,k,a,b) { return id-1; }' 'if same_formula(&s,id-1,k,a,b) { return id; }' \
                "cache hit" "returned ID at operation"
            reject_insert 'push(&mut s.f.list,k);' 'push(&mut s.f.list,CONSTANT);' \
                "wrong append" "node at ID"
            reject_insert 'set(&mut s.heads,h,new+1);' 'set(&mut s.heads,h,new+2);' \
                "wrong cache ID" "cache at ID"
            reject_insert 'if k == NEGATION { return operand(&s,a,1); }' 'if k == NEGATION { return operand(&s,a,1)+1; }' \
                "wrong keep" "returned ID at operation"
        fi ;;
    scoped_render)
        cp "$obligations/ob_render.mkt" "$obligations/ob_world.mkt" "$here/ScopedRender.lean" .
        "$NATIVE_PROOF_AUDIT" scoped_render 0 > 0.lean
        if (( mutations )); then
            for i in 1 2 3 4; do
                "$NATIVE_PROOF_AUDIT" scoped_render "$i" > "$i.lean"
            done
            bash "$here/run_mutations.sh" "$tmp" ScopedRenderControl.lean \
                ScopedRenderControl ScopedRenderControl
        fi
        echo "Checked ordinary substitution and recursive let emission against the renderer of the obligations." ;;
    vector_slice|field_slice)
        cp "$native/"np_{windows,goal,prep,term,num}.mkt "$here/runner/$key.tsv" .
        if [[ $key == vector_slice ]]; then
            cp "$here/VectorSlice.lean" .
        else
            cp "$native/np_map.mkt" "$obligations/ob_datatypes.mkt" "$here/FieldSlice.lean" .
        fi
        "$NATIVE_PROOF_AUDIT" "$key" "$mutations" ;;
    *) usage 2 >&2 ;;
esac
