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
cd "$tmp"
cp "$root/crates/kamotsu/src/native_proof/lower.rs" "$here/observer/affine_atom.rs.in" "$here/observer/affine_atom.tsv" .
atom() { "$NATIVE_PROOF_AUDIT" atom "$1"; }
run() {
    rustc --edition=2024 -Dwarnings -O observe.rs -o observe
    ./observe < rows > "$1"
}
atom 0 > observe.rs
"$cases" || exit 0
atom 6 > rows
run actual
atom 7 > AtomCases.lean
(
    cd "$formal"
    export LEAN_PATH=${LEAN_PATH:-$formal/.lake/build/lib/lean}
    lean --root "$tmp" -DwarningAsError=true -o "$tmp/AtomCases.olean" "$tmp/AtomCases.lean"
    LEAN_PATH="$tmp:$LEAN_PATH" leanchecker AtomCases
)
for i in 1 2 3 4 5; do
    atom "$i" > observe.rs
    run changed
    if cmp -s actual changed; then
        echo "Unobserved atom constructor mutation $i" >&2
        exit 1
    fi
done
echo '70 Rust rows matched independently checked Lean requests and 5 changed Rust constructors were detected.'
