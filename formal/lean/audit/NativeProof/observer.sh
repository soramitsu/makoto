#!/usr/bin/env bash
# Compile production Rust observers. Makoto stages both sides of each
# comparison and the Lean kernel or interpreter checks the generated cases.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
native=$root/crates/kamotsu/src/native_proof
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
link=--ukehi
cd "$root"
if [[ $key == sparse_goal ]]; then
    link=--sparse
    cargo build --locked --offline -p ukehi -p makoto-front -p makoto-interp --message-format=json > "$tmp/cargo.jsonl"
else
    cargo build --locked --offline -p ukehi --message-format=json > "$tmp/cargo.jsonl"
fi
cd "$formal"
export LEAN_PATH=${LEAN_PATH:-$formal/.lake/build/lib/lean}
ln -s "$native" "$tmp/native"
cp "$native/lower.rs" "$tmp/original"
lower=$tmp/original
source=$tmp/observer.rs
records=$tmp/records
audit() { "$OBSERVER_AUDIT" "$@"; }
compile() {
    sh "$here/interpreter_driver.sh" "$link" "$tmp/cargo.jsonl" "$source" "$tmp/observe"
}
observe() {
    compile
    "$tmp/observe" > "$records"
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
        for i in 0 1 2 3 4; do
            audit symbolic "$lower" "$controls" "$i" "$here/scalar_dag.rs" 0 > "$source"
            rustc --edition=2021 -Dwarnings "$source" -o "$tmp/symbolic"
            "$tmp/symbolic" > "$tmp/$i.table"
            if ((i)) && cmp -s "$tmp/0.table" "$tmp/$i.table"; then
                echo "Unobserved symbolic dispatch change $i" >&2
                exit 1
            fi
            audit dispatch "$tmp/$i.table" "$controls" "$i" >> "$target"
        done
        audit symbolic "$lower" "$controls" 0 "$data/insert.rs.in" 2 >> "$target"
        audit symbolic "$lower" "$controls" 5 "$data/insert.rs.in" 3 >> "$target"
        if ! "$write"; then diff -u "$here/ScalarSource.lean" "$target"; fi
        audit concrete "$lower" "$data/scalar_forms.json" "$controls" "$here/scalar_runtime.rs" > "$source"
        observe
        if "$write"; then cp "$target" "$here/ScalarSource.lean"; fi
        echo "Matched 540 symbolic dispatches, 100 concrete valuations and partially lowered list premises. Distinguished nine mutations." ;;
    boolean_traversal|direct_let)
        link=--json
        n=1
        if [[ $key == direct_let ]]; then
            scoped=1 unit=Checked
            if "$mutations"; then n=12; fi
            cp "$lower" "$tmp/lower.rs"
            cp "$native/lower_prefix.rs" "$native/search.rs" "$tmp/"
            cp "$here/direct_let_matrices.rs" "$tmp/matrices.rs"
        else
            scoped=0 unit=Observed
            if "$mutations"; then n=7; fi
        fi
        audit typed-source "$lower" "$data/$key.json" "$data/$key.tsv" "$n" "$scoped" "$here/$key.rs" > "$source"
        observe
        cat "$data/$key.lean.in" > "$tmp/$unit.lean"
        audit typed-checks "$records" "$data/$key.json" "$data/$key.tsv" "$n" "$scoped" >> "$tmp/$unit.lean"
        check "$unit"
        if [[ $key == direct_let ]]; then
            echo "Lean matched 36 calls in 16 scoped-let scenarios and three complete goal translations, and distinguished $((n-1)) compiled mutations."
        else
            echo "Lean matched 16 production Boolean graphs and distinguished $((n-1)) mutations."
        fi ;;
    mixed_integer)
        audit integer-rust "$lower" "$data/scalar_forms.json" "$data/$key.json" "$data/$key.tsv" "$data/$key.rs.in" > "$source"
        observe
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
        audit visitor "$lower" "$inputs" "$data/$key.rs.in" "$kind" > "$source"
        observe
        cat "$data/$key.lean.in" > "$tmp/$unit.lean"
        audit cases "$records" "$inputs" "$kind" >> "$tmp/$unit.lean"
        case "$key" in
            mixed_compare_cases)
                check "$unit"
                echo "72 compiled Rust comparisons matched exact gate IDs and graphs or overflow refusal ($(grep -c '^none$' "$records") overflows)." ;;
            mixed_scalar_cases)
                run "$unit"
                echo "Matched 40 mixed terms on result sort, root ID, graph nodes and ordered columns, plus 17 refusal cases." ;;
            mixed_partial_cases)
                check "$unit"
                echo "Matched 10 compound hypothesis runs on errors, roots, graphs, ordered slots, cached values and length facts." ;;
        esac ;;
    mixed_visit_limits)
        cp "$native/lower_prefix.rs" "$tmp/"
        audit instrument "$lower" > "$source"
        cat "$here/$key.rs" >> "$source"
        observe
        cat "$data/$key.lean.in" > "$tmp/VisitLimitCases.lean"
        audit boundary "$records" "$data/$key.txt" >> "$tmp/VisitLimitCases.lean"
        run VisitLimitCases
        echo "Matched every attempted depth and the shared counter in eight goals. 4096 visits and depth 128 passed. Visit 4097 and depth 129 refused." ;;
    scoped_visits)
        n=1
        if "$mutations"; then n=7; fi
        cp "$native/lower_prefix.rs" "$native/search.rs" "$tmp/"
        for ((i=0; i<n; i++)); do
            name=baseline
            if ((i)); then name=$(audit name "$data/$key.json" "$i"); fi
            [[ $name =~ ^[a-z_]+$ ]]
            mkdir "$tmp/$name"
            ln -s "$tmp/lower_prefix.rs" "$tmp/search.rs" "$tmp/$name/"
            audit scoped-source "$lower" "$data/$key.json" "$i" "$here/ScopedVisits.lean" > "$tmp/$name/lower.rs"
            cat "$here/$key.rs" >> "$tmp/$name/lower.rs"
        done
        audit scoped-driver "$data/$key.json" "$n" > "$source"
        observe
        cat "$data/$key.lean.in" > "$tmp/ScopedVisitsObserved.lean"
        audit scoped-checks "$records" "$n" >> "$tmp/ScopedVisitsObserved.lean"
        check ScopedVisitsObserved
        echo "Matched 66 scoped calls and 10 whole-goal production/search and replay pairs. Distinguished $((n-1)) compiled mutations." ;;
    sparse_goal)
        n=1
        if "$mutations"; then n=10; fi
        cp "$native/lower_prefix.rs" "$tmp/"
        for ((i=0; i<n; i++)); do
            printf '%s\n' '#![allow(dead_code,unused_imports)]' '#[path="native/kernel.rs"] mod kernel;' > "$source"
            audit sparse-source "$lower" "$data/$key.json" "$i" "$tmp/lower_prefix.rs" >> "$source"
            cat "$here/$key.rs" >> "$source"
            if ((i==0)); then
                observe
                audit goals "$records" > "$tmp/ObservedMixedGoals.lean"
                check ObservedMixedGoals
                cat "$here/mixed_product_observed.lean.in" > "$tmp/ObservedProductGoals.lean"
                audit products "$records" >> "$tmp/ObservedProductGoals.lean"
                check ObservedProductGoals
                echo "Matched both sparse matrices and mixed goals, six product goals and four term/depth boundaries, including kernel verdicts."
            else
                compile
                name=$(audit name "$data/$key.json" "$i")
                reason=$(audit reason "$data/$key.json" "$i")
                if "$tmp/observe" > "$records" 2> "$tmp/errors" || ! grep -Fq -- "$reason" "$tmp/errors"; then
                    cat "$tmp/errors" >&2
                    echo "Missing expected rejection for $name" >&2
                    exit 1
                fi
                echo "Compiled control rejected: $name"
            fi
        done ;;
    pruned_receipt)
        {
            echo '#![allow(dead_code)]'
            for module in lower lower_prefix search abstraction quantifiers context conditionals division \
                          instantiate instances specialize premises lifted polynomial; do
                printf '#[path="native/%s.rs"] mod %s;\n' "$module" "$module"
            done
            audit pruned "$native/linear4.rs" "$native/cases.rs"
            cat "$here/$key.rs"
        } > "$source"
        observe
        audit fixture "$records" > "$tmp/generated"
        if "$write"; then cp "$tmp/generated" "$here/PrunedReceiptData.lean"
        else diff -u "$here/PrunedReceiptData.lean" "$tmp/generated"; fi
        cp "$data/PrunedRows.lean.in" "$tmp/PrunedRows.lean"
        run PrunedRows
        echo "Matched ordered Rust matrices for cuts [1] and [2,3], six refused selections, inconsistent roots, and accepted and edited receipts." ;;
esac
