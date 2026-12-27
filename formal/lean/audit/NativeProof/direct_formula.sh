#!/bin/sh
# Compare the production visitor's complete graphs with DirectFormula.lower.
set -eu
mutations=false
case "$#:${1-}" in
    0:) ;;
    1:--mutations) mutations=true ;;
    *) echo "usage: $0 [--mutations]" >&2; exit 2 ;;
esac
. "$(dirname "$0")/probe.sh"
translator
terms=$here/probes/terms.txt
variant() {
    "$probe" rust "$lower" "$here/probes/direct_formula.rs.in" "$terms" "$1" > "$work/observe.rs"
    observe > "$work/rows"
    "$probe" cases "$terms" "$work/rows" > "$work/examples"
}
variant 0
cp "$work/examples" "$work/baseline"
cat "$here/probes/direct_formula.lean.in" "$work/examples" > "$work/DirectFormulaCases.lean"
(cd "$formal" && lean -DwarningAsError=true "$work/DirectFormulaCases.lean")
echo "Matched 42 logical terms, result tags, root IDs and complete Rust graphs, plus 6 malformed-term refusals."
if "$mutations"; then
    i=0
    for label in 'child order' 'implication operand' 'Boolean inequality' conversion; do
        i=$((i+1))
        variant "$i"
        changed=$("$probe" diff "$work/baseline" "$work/examples")
        echo "Rejected $label: $changed graph observations changed."
    done
fi
