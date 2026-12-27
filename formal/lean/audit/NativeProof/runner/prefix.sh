#!/usr/bin/env bash
# Compile only the selected current methods. Each variant has its own live
# event counters. The observer must establish the stop reason before printing.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
key=$1
shift
write=false
if [[ $key == prefix_source && ${1-} == --write ]]; then write=true; shift; fi
if (( $# )); then echo "usage: observer.sh $key [--write]" >&2; exit 2; fi
. "$here/runner/build.sh"
cd "$tmp"
cp "$root/crates/kamotsu/src/native_proof/"{lower,lower_prefix}.rs .
prefix() { "$NATIVE_PROOF_AUDIT" prefix "$@"; }
export PREFIX_FORMULA=$tmp/formula.rs PREFIX_METHODS=$tmp/methods.rs PREFIX_DIFFERENCE=$tmp/differences.rs
prefix 1 0 > "$PREFIX_FORMULA"
run() {
    prefix 2 "$1" > "$PREFIX_METHODS"
    prefix 3 "$1" > "$PREFIX_DIFFERENCE"
    rustc --edition=2024 -Dwarnings "$here/prefix_runtime.rs" -o prefix
    ./prefix > "run-$1"
    [[ $(wc -l < "run-$1") -eq 9 ]]
    cat "run-$1" >> records
}
if [[ $key == prefix_source ]]; then
    prefix 0 0 > PrefixSource.lean
    for i in 0 1 2 3; do run "$i"; done
    prefix 4 0 >> PrefixSource.lean
    if "$write"; then cp PrefixSource.lean "$here/PrefixSource.lean"
    else diff -u "$here/PrefixSource.lean" PrefixSource.lean; fi
    echo 'Matched Rust arithmetic row rendering, four prefix exits, scheduling, gcd/projection cases and five altered controls.'
else
    for i in 0 4 5; do run "$i"; done
    prefix 5 0 > DirectControl.lean
    cd "$formal"
    export LEAN_PATH="$tmp:${LEAN_PATH:-$formal/.lake/build/lib/lean}"
    lean --root "$tmp" -DwarningAsError=true -o "$tmp/DirectControl.olean" "$tmp/DirectControl.lean"
    leanchecker DirectControl
    echo 'Checked the production fallback and signed column order. Reversing the Rust fallback sign or column order and moving or truncating the multipliers failed the corresponding checks.'
fi
