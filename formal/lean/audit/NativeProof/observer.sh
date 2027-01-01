#!/usr/bin/env bash
# Compile observers into copies of the production lowerer. Makoto stages both
# sides of each comparison and the Lean kernel or interpreter checks the
# generated cases.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
lowerer=$root/toolchain/nativeproof/np_lower.mkt
data=$here/observer

usage() {
    echo "usage: $0 CHECK [--mutations] [--cases] [--write]"
    exit "$1"
}
key=${1-}
case "$key" in
    prefix_source|direct_receipt_controls) exec bash "$here/runner/prefix.sh" "$@" ;;
    affine_atom) shift; exec bash "$here/runner/atom.sh" "$@" ;;
    boolean_traversal|direct_let|mixed_integer|scalar_dag) ;;
    mixed_compare|mixed_compare_cases|mixed_scalar_cases|mixed_partial_cases|mixed_visit_limits|scoped_visits|sparse_goal|pruned_receipt) ;;
    --help|-h) usage 0 ;;
    *) usage 2 >&2 ;;
esac
shift
mutations=false
write=false
cases=false
projection=("$here/lowering.sh" mixed_compare)
for arg in "$@"; do
    case "$key:$arg" in
        mixed_compare:--cases) cases=true ;;
        mixed_compare:--mutations|mixed_compare:--write) projection+=("$arg") ;;
        scoped_visits:--mutations|sparse_goal:--mutations|boolean_traversal:--mutations|direct_let:--mutations) mutations=true ;;
        pruned_receipt:--write|scalar_dag:--write) write=true ;;
        *) usage 2 >&2 ;;
    esac
done
if [[ $key == mixed_compare ]]; then
    bash "${projection[@]}"
    "$cases" || exit 0
    key=mixed_compare_cases
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof-observer.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${OBSERVER_AUDIT:-} ]]; then
    cp -R "$data/src" "$data/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    OBSERVER_AUDIT=$tmp/target/debug/observer_audit
fi
work=$tmp
. "$here/production/tools.sh"
cd "$formal"
export LEAN_PATH=${LEAN_PATH:-$formal/.lake/build/lib/lean}
records=$tmp/records
audit() { "$OBSERVER_AUDIT" "$@"; }
# copies COUNT SOURCE: copy 0 has the text of SOURCE and every other copy one
# edit of observer/$key.json.
copies() {
    for ((copy=0; copy<$1; copy++)); do
        if ((copy)); then audit variant "$2" "$data/$key.json" "$copy" > "$tmp/lower_$copy.mkt"
        else cp "$2" "$tmp/lower_0.mkt"; fi
    done
}
# visitors COUNT [SOURCE]: the program `observe` runs one table through every
# copy. LOWER_OBSERVER names a finished program for the unchanged lowerer.
visitors() {
    if [[ $# == 1 && $1 == 1 && -n ${LOWER_OBSERVER:-} ]]; then
        cp "$LOWER_OBSERVER" "$tmp/observe"
        return
    fi
    copies "$1" "${2:-$lowerer}"
    production_visitors "$tmp/observe" "$1" observe visitors
}
check() {
    lean --root "$tmp" -DwarningAsError=true -o "$tmp/$1.olean" "$tmp/$1.lean"
    LEAN_PATH="$tmp:$LEAN_PATH" leanchecker "$1"
}
run() {
    lean --root "$tmp" -DwarningAsError=true --run "$tmp/$1.lean"
}
case "$key" in
    scalar_dag)
        controls=$data/scalar_dag.json
        target=$tmp/ScalarSource.lean
        cp "$data/scalar_dag.lean.in" "$target"
        copies 10 "$lowerer"
        set --
        for i in 0 1 2 3 4; do
            audit symbolic "$tmp/lower_$i.mkt" "$here/production/lower/symbolic.mkt.in" > "$tmp/symbolic_$i.mkt"
            set -- "$@" "symbolic_$i=$tmp/symbolic_$i"
        done
        cat > "$tmp/dispatch.mkt" <<'MAKOTO'
use std::decimal::argument;
fn run() -> Option<bool> uses env, alloc, io {
    let n = argument(1,4)?;
    if n == 0 { return Some(symbolic_0::dispatches()); }
    if n == 1 { return Some(symbolic_1::dispatches()); }
    if n == 2 { return Some(symbolic_2::dispatches()); }
    if n == 3 { return Some(symbolic_3::dispatches()); }
    if n == 4 { return Some(symbolic_4::dispatches()); }
    None
}
MAKOTO
        production_driver >> "$tmp/dispatch.mkt"
        seed=$(production_seed)
        MAKOTO_SEED=$seed sh "$here/production/build.sh" "$tmp/dispatch.mkt" "$tmp/symbolic" "$@" >&2
        for i in 0 1 2 3 4; do
            "$tmp/symbolic" "$i" > "$tmp/$i.table"
            if ((i)) && cmp -s "$tmp/0.table" "$tmp/$i.table"; then
                echo "Unobserved symbolic dispatch change $i" >&2
                exit 1
            fi
            audit dispatch "$tmp/$i.table" "$controls" "$i" >> "$target"
        done
        audit gate-tags "$tmp/lower_0.mkt" "$data/insert.mkt.in" 0 >> "$target"
        audit gate-tags "$tmp/lower_5.mkt" "$data/insert.mkt.in" 1 >> "$target"
        if ! "$write"; then diff -u "$here/ScalarSource.lean" "$target"; fi
        audit scalar-forms "$lowerer" "$data/scalar_forms.json"
        {
            echo 'fn run() -> Option<bool> uses alloc, io {'
            echo '    let mut good = lower_0::agrees();'
            for i in 1 2 3 4 5 6 7 8 9; do
                echo "    if lower_$i::agrees() { eprint_bytes(b\"scalar change $i has the expected values\\n\"); good = false; }"
            done
            echo '    Some(good)'
            echo '}'
            production_driver
        } > "$tmp/driver.mkt"
        production_lowerers "$tmp/observe" 10 visitors scalars
        "$tmp/observe"
        if "$write"; then cp "$target" "$here/ScalarSource.lean"; fi
        echo "Matched 540 symbolic dispatches, 100 concrete valuations and partially lowered list premises. Distinguished nine mutations." ;;
    boolean_traversal|direct_let)
        n=1
        if [[ $key == direct_let ]]; then
            scoped=1 unit=Checked
            if "$mutations"; then n=12; fi
        else
            scoped=0 unit=Observed
            if "$mutations"; then n=7; fi
        fi
        visitors "$n"
        "$tmp/observe" "$key" "$data/$key.tsv" > "$records"
        if ((scoped)); then
            # The whole goals run through the unchanged lowerer only.
            "$tmp/observe" matrices "$data/$key.tsv" >> "$records"
        fi
        cat "$data/$key.lean.in" > "$tmp/$unit.lean"
        audit typed-checks "$records" "$data/$key.json" "$data/$key.tsv" "$n" "$scoped" >> "$tmp/$unit.lean"
        check "$unit"
        if [[ $key == direct_let ]]; then
            echo "Lean matched 36 calls in 16 scoped-let scenarios and three complete goal translations, and distinguished $((n-1)) compiled mutations."
        else
            echo "Lean matched 16 production Boolean graphs and distinguished $((n-1)) mutations."
        fi ;;
    mixed_integer)
        audit forms "$lowerer" "$data/integer_forms.json"
        visitors 8
        "$tmp/observe" "$key" "$data/$key.tsv" > "$records"
        audit integer-lean "$data/$key.tsv" "$data/$key.lean.in" > "$tmp/Terms.lean"
        run Terms > "$tmp/model"
        audit integer-checks "$records" "$tmp/model"
        echo "Matched 24 typed integer terms and distinguished 7 compiled mutations." ;;
    mixed_compare_cases|mixed_scalar_cases|mixed_partial_cases)
        inputs=$data/$key.tsv
        case "$key" in
            mixed_compare_cases) kind=1 unit=MixedCompareCases ;;
            mixed_scalar_cases) kind=2 unit=MixedScalarCases ;;
            mixed_partial_cases) kind=3 unit=MixedPartialObserved inputs=$data/$key.txt ;;
        esac
        visitors 1
        "$tmp/observe" "$key" "$inputs" > "$records"
        cat "$data/$key.lean.in" > "$tmp/$unit.lean"
        audit cases "$records" "$inputs" "$kind" >> "$tmp/$unit.lean"
        case "$key" in
            mixed_compare_cases)
                check "$unit"
                echo "72 compiled comparisons matched exact gate IDs and graphs or overflow refusal ($(grep -c '^none$' "$records") overflows)." ;;
            mixed_scalar_cases)
                run "$unit"
                echo "Matched 40 mixed terms on result sort, root ID, graph nodes and ordered columns, plus 17 refusal cases." ;;
            mixed_partial_cases)
                check "$unit"
                echo "Matched 10 compound hypothesis runs on errors, roots, graphs, ordered slots, cached values and length facts." ;;
        esac ;;
    mixed_visit_limits)
        audit visits "$lowerer"
        audit instrument "$lowerer" "$data/visit_hook.json" > "$tmp/traced"
        visitors 1 "$tmp/traced"
        "$tmp/observe" "$key" "$data/$key.txt" > "$records"
        cat "$data/$key.lean.in" > "$tmp/VisitLimitCases.lean"
        audit boundary "$records" "$data/$key.txt" >> "$tmp/VisitLimitCases.lean"
        run VisitLimitCases
        echo "Matched every attempted depth and the shared counter in eight goals. 4096 visits and depth 128 passed. Visit 4097 and depth 129 refused." ;;
    scoped_visits)
        n=1
        if "$mutations"; then n=7; fi
        audit limits "$lowerer" "$here/ScopedVisits.lean"
        visitors "$n"
        "$tmp/observe" "$key" "$data/$key.json" > "$records"
        cat "$data/$key.lean.in" > "$tmp/ScopedVisitsObserved.lean"
        audit scoped-checks "$records" "$n" >> "$tmp/ScopedVisitsObserved.lean"
        check ScopedVisitsObserved
        echo "Matched 66 scoped calls and 10 whole-goal production/search and replay pairs. Distinguished $((n-1)) compiled mutations." ;;
    sparse_goal)
        n=1
        if "$mutations"; then n=10; fi
        # The verdicts come from the stored arithmetic checker. The observer
        # refuses a Core program without the audited digest.
        checker=$here/scalar_sources/fixture/core.json
        audit instrument "$lowerer" "$data/goal_hooks.json" > "$tmp/traced"
        {
            printf '%s\n' 'use std::file_args::path_argument;' 'fn run() -> Option<bool> uses env, fs, alloc, io {' \
                '    let path = path_argument(1)?;' '    let copy = std::decimal::argument(2,9)?;' \
                '    let core = match std::fs::read(&path,16777216) { Ok(b) => b, Err(_) => { return None; }, };' \
                '    let mut k = np_audited::kernel(&core)?;'
            for ((i=0; i<n; i++)); do echo "    if copy == $i { let ok = lower_$i::goals(&mut k); return Some(ok); }"; done
            printf '%s\n' '    None' '}'
            production_driver
        } > "$tmp/driver.mkt"
        copies "$n" "$tmp/traced"
        production_lowerers "$tmp/observe" "$n" visitors goals
        for ((i=0; i<n; i++)); do
            if ((i==0)); then
                "$tmp/observe" "$checker" 0 > "$records"
                audit goals "$records" > "$tmp/ObservedMixedGoals.lean"
                check ObservedMixedGoals
                cat "$here/mixed_product_observed.lean.in" > "$tmp/ObservedProductGoals.lean"
                audit products "$records" >> "$tmp/ObservedProductGoals.lean"
                check ObservedProductGoals
                echo "Matched both sparse matrices and mixed goals, six product goals and four term/depth boundaries, including kernel verdicts."
            else
                name=$(audit name "$data/$key.json" "$i")
                reason=$(audit reason "$data/$key.json" "$i")
                if "$tmp/observe" "$checker" "$i" > "$records" 2> "$tmp/errors" || ! grep -Fq -- "$reason" "$tmp/errors"; then
                    cat "$tmp/errors" >&2
                    echo "Missing expected rejection for $name" >&2
                    exit 1
                fi
                echo "Compiled control rejected: $name"
            fi
        done ;;
    pruned_receipt)
        cat "$root/toolchain/nativesearch/ns_search.mkt" "$here/production/lower/selections.mkt.in" > "$tmp/ns_search.mkt"
        production_observer pruned PRUNED_OBSERVER "ns_search=$tmp/ns_search"
        "$PRUNED_OBSERVER" > "$records"
        audit fixture "$records" > "$tmp/generated"
        if "$write"; then cp "$tmp/generated" "$here/PrunedReceiptData.lean"
        else diff -u "$here/PrunedReceiptData.lean" "$tmp/generated"; fi
        cp "$data/PrunedRows.lean.in" "$tmp/PrunedRows.lean"
        run PrunedRows
        echo "Matched ordered matrices for cuts [1] and [2,3], six refused selections, inconsistent roots, and accepted and edited receipts." ;;
esac
