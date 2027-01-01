#!/usr/bin/env bash
# Check the reviewed constructor, execute its body on the signed corpus,
# and require an observable change from every counterfactual constructor.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
(( $# <= 1 )) || exit 2
case "${1-}" in
    '') (( $# == 0 )) || exit 2; cases=false ;;
    --cases) cases=true ;;
    --help|-h) echo 'usage: observer.sh affine_atom [--cases]'; exit 0 ;;
    *) exit 2 ;;
esac
. "$here/runner/build.sh"
work=$tmp
. "$here/production/tools.sh"
cd "$tmp"
native=$root/toolchain/nativeproof
cp "$native/np_lower.mkt" "$native/np_rows.mkt" "$here/observer/affine_atom.tsv" .
atom() { "$NATIVE_PROOF_AUDIT" atom "$1"; }
atom 0
"$cases" || exit 0
# One program holds the lowerer and five changed copies. A copy with a changed
# reduction has its own function for it.
cp np_lower.mkt lower_0.mkt
production_change np_lower.mkt 'let v = at(&s,row,0) >= 0;' 'let v = at(&s,row,0) > 0;' > lower_1.mkt
reduction() {
    production_change np_lower.mkt 'np_rows::reduce(' 'changed_reduce(' > "lower_$1.mkt"
    production_change np_rows.mkt "$2" "$3" | awk '/^pub fn reduce\(/ { on = 1 } on { print } /^}/ { on = 0 }' |
        sed -e 's/^pub fn reduce(/fn changed_reduce(/' -e 's/ magnitude(/ np_num::magnitude(/' >> "lower_$1.mkt"
}
reduction 2 'let mut divisor = 0u128;' 'let mut divisor = 1u128;'
reduction 3 'q = np_num::div(v,divisor as% i128).v;' 'q = v / (divisor as% i128);'
reduction 4 'let mut q = if v < 0 {' 'let mut q = if v <= 0 {'
reduction 5 'cells[from+2*i] = low(q);' 'if i > 0 && !wide { q = v; } cells[from+2*i] = low(q);'
if [[ -z ${ATOM_OBSERVER:-} ]]; then
    production_visitors "$tmp/observe" 6 probe_visitors visitors probes
    ATOM_OBSERVER=$tmp/observe
fi
atom 6 > rows
"$ATOM_OBSERVER" atoms rows > all
[[ $(wc -l < all) -eq 420 ]] || exit 1
sed -n 1,70p all > actual
atom 7 > AtomCases.lean
(
    cd "$formal"
    export LEAN_PATH=${LEAN_PATH:-$formal/.lake/build/lib/lean}
    lean --root "$tmp" -DwarningAsError=true -o "$tmp/AtomCases.olean" "$tmp/AtomCases.lean"
    LEAN_PATH="$tmp:$LEAN_PATH" leanchecker AtomCases
)
for i in 1 2 3 4 5; do
    sed -n "$((70*i+1)),$((70*i+70))p" all > changed
    if cmp -s actual changed; then
        echo "Unobserved atom constructor mutation $i" >&2
        exit 1
    fi
done
echo '70 rows of the production lowerer matched independently checked Lean requests and 5 changed constructors were detected.'
