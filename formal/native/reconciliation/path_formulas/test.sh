#!/bin/sh
# Compare exact DIMACS bytes with the independent circuit translator.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/path_formulas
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
    "$bin" "$1" "$here/$2.json" >actual
    test "$(digest actual)" = "$3"
}
reject() {
    if "$bin" "$@" >actual 2>error || [ -s actual ]; then
        echo "accepted malformed input for $*" >&2
        exit 1
    fi
    grep -Fxq 'invalid path formula' error
}

compare expression all-4 1f12665a2a350e10d0762b1f867896ae322c52c4db852fed8322d3412115f7d7
compare path path-129 cce90ff75480f36bc8d15f2f0b575b874cdd7cb8c04311ae085888e911eaec34
compare expression core-adaptive bdd03f0a97571abb1a6d5bd515d8beba3b7b2dafd6bfb8c32c1d58dd4f6c9fce
compare expression core-residual 90797d4d184e5c5218bcaad25715076640c06e02feb7a95c4e0b05bdab896ada

# Reject future references, mixed widths and sorts, undeclared operators,
# bogus bit strings, dynamic shifts, malformed slices and missing claims.
for row in \
    '[[["not",0,0]]]' \
    '[[["input",2],["input",3],["=",0,0,1]]]' \
    '[[["input",0],["input",1],["=",0,0,1]]]' \
    '[[["input",0],["undocumented",0,0,0]]]' \
    '[[["literal",0,"2"]]]' \
    '[[["literal",0,"00"]]]' \
    '[[["input",1],["bvlshr",1,0,0],["=",0,1,0]]]' \
    '[[["input",1],["extract",1,0,1,1],["=",0,1,0]]]' \
    '[[["input",1],["ite",1,0,0,0],["=",0,1,0]]]' \
    '[[["input",0],["input",1],["and",0,0,1]]]' \
    '[[["input",1]]]' \
    '[[["input",4097],["=",0,0,0]]]'; do
    printf '%s' "$row" >bad
    reject expression bad
done
printf '%s' '[[["input",0]],[0],[]]' >bad
reject path bad
reject path "$here/all-4.json"
reject expression "$here/path-129.json"
reject expression "$here/all-4.json" extra

# Model two paths per head with distinct formula and proof digests.
# Check exact label ordering, body binding, full coverage and allowed cuts.
dd if=/dev/zero of=body bs=3956 count=1 2>/dev/null
hash=$(digest body)
a=$(digest "$here/all-4.json")
b=$(digest "$here/path-129.json")
{
    printf '[['
    seq 0 988 | paste -sd, -
    printf '],['
    for head in 0 84 761 805; do
        if [ "$head" != 0 ]; then printf ','; end=$head; else end=84; fi
        printf '[%s,0,-1,"%s","%s"],[%s,1,%s,"%s","%s"]' "$head" "$a" "$b" "$head" "$end" "$b" "$a"
    done
    printf ']]'
} >records
{
    printf '{"body":"%s","paths":8,"certificates":{' "$hash"
    for head in 0 84 761 805; do
        if [ "$head" != 0 ]; then printf ','; end=$head; else end=84; fi
        printf '"%s-0-return":["%s","%s"],"%s-1-%s":["%s","%s"]' "$head" "$a" "$b" "$head" "$end" "$b" "$a"
    done
    printf '}}'
} >expected
"$bin" inventory body records >actual
cmp expected actual
for edit in 's/987,988/987/' 's/987,988/988,987/' 's/84,1,84/84,1,805/' \
            's/84,1,84/84,0,84/' 's/805,0,-1/806,0,-1/' 's/-1,"/-1,"g/'; do
    sed "$edit" records >bad
    reject inventory body bad
done
printf 'x' >>body
reject inventory body records
echo 'Matched four DIMACS encodings and eight path records. Rejected 23 changes.'
