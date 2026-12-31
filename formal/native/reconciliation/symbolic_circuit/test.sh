#!/bin/sh
# Compare exact DIMACS bytes with the independent circuit translator.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/symbolic_circuit"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

cd "$dir"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
compare() {
    "$bin" "$1" "$2" "$here/$3.json" >actual
    test "$(digest actual)" = "$4"
}
reject() {
    if "$bin" "$@" >actual 2>error || [ -s actual ]; then
        echo "accepted malformed input for $*" >&2
        exit 1
    fi
    return 0
}

compare expression base ../path_formulas/all-4 1f12665a2a350e10d0762b1f867896ae322c52c4db852fed8322d3412115f7d7
compare path base ../path_formulas/path-129 cce90ff75480f36bc8d15f2f0b575b874cdd7cb8c04311ae085888e911eaec34
compare expression base ../path_formulas/core-adaptive bdd03f0a97571abb1a6d5bd515d8beba3b7b2dafd6bfb8c32c1d58dd4f6c9fce
compare expression base ../path_formulas/core-residual 90797d4d184e5c5218bcaad25715076640c06e02feb7a95c4e0b05bdab896ada

compare expression sleigh extended 6b713f3b7263bc88ef8ba770350a7b54a8e2b5e478983d9adf95f0bf88cd104b
compare expression sleigh counter 00ea47c5e69ab9a6394cf7856f4668e069274c2293b63088c7d96ac24be01920
compare expression vector vector 89148e206b7446ed9ea6100c8464cea058507a533158e12b16e191e41b2b153d
compare expression vector variable f8620434277303321faa782cb55c37215f46b31778d098d609196d8ef63e226f
compare trace base trace 8bffda204ec48c5932410baa8694bdb31fc14b55786e573c3ee1e1dcfe7cc7cb
tr -d '[:space:]' <"$here/../adaptive_checks/circuit.json" >expected
cmp actual expected

for file in correct reversed; do
    "$bin" selector base "$here/$file.json" >actual
    test "$(cat actual)" = null
done
sed 's/"bvadd",64,260,262/"bvadd",64,262,262/' "$here/correct.json" >duplicate
reject selector base duplicate
grep -Fxq 'different vector count' error
printf '%s' '[[["input",8]],[0],[0]]' >bad
reject selector base bad
grep -Fxq 'selector width' error

# Preserve each observer's instruction set even when a wider profile
# could produce well-formed clauses for the same input.
reject expression base "$here/extended.json"
reject expression paths "$here/extended.json"
reject expression sleigh "$here/variable.json"
grep -Fxq 'unexpected multiplication width' error
reject expression sleigh "$here/vector.json"
reject expression unknown "$here/vector.json"
for row in \
    '[[["not",0,0]]]' \
    '[[["input",2],["input",3],["=",0,0,1]]]' \
    '[[["input",1],["input",0],["=",0,0,1]]]' \
    '[[["input",1]]]' \
    '[[["literal",0,"2"]]]' \
    '[[["literal",0,"00"]]]' \
    '[[["input",1],["extract",1,0,1,1],["=",0,1,0]]]' \
    '[[["input",0],["input",1],["and",0,0,1]]]' \
    '[[["input",0],["unknown",0,0,0]]]' \
    '[[["input",1],["ite",1,0,0,0],["=",0,1,0]]]' \
    '[[["input",4097],["=",0,0,0]]]'; do
    printf '%s' "$row" >bad
    reject expression base bad
done
printf '%s' '[[["input",8],["bvshl",8,0,0]],[1]]' >bad
reject words paths bad
grep -Fxq 'nonconstant shift' error
printf '%s' '[[["input",8],["bvmul",8,0,0]],[1]]' >bad
reject words base bad
grep -Fxq 'unsupported operation' error
printf '%s' '[[["input",0]],[0],[]]' >bad
reject path base bad
printf '%s' '[[["input",8],["bvudiv",8,0,0]],[1]]' >bad
reject words vector bad
echo "Matched eight DIMACS streams, the full circuit trace and two selector orders."
