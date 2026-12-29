#!/bin/sh
# Small two-bank trace and exact output pins from the independent reader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/typed_calls"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cp "$here/fixtures/"* "$work"
cd "$work"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "accepted changed input $*" >&2
        exit 1
    fi
    grep -q 'invalid typed argument' err
}
set -- instrs64.sail instrs32.sail prelude.sail types.sail
"$bin" calls metadata.json direct.txt "$@" > result
test "$(head -n1 result | jq -cS .)" = '{"enums":3,"positions":{"bool":2,"enum":3,"int64_t":7,"lbits":1,"sail_int":5,"sbits":1,"uint64_t":1,"unit":1},"signatures":8}'
tail -n+2 result > calls.sail
test "$(shasum -a 256 calls.sail | cut -d' ' -f1)" = 8f4c7ed8c8197e13ef6602300ff4942ddc1892f4494f63b04eeb5b3843c76906
case_check() {
    "$bin" "$1" calls.sail > edit
    test "$(shasum -a 256 edit | cut -d' ' -f1)" = "$2"
    printf '%s.sail' "$1" > name
    printf 'Type error at %s.sail:%s.1\n' "$1" "$3" > message
    test "$("$bin" diagnostic name calls.sail edit message)" = "$3"
    reject diagnostic name calls.sail calls.sail message
    printf 'Type error at %s.sail:1.1\n' "$1" > message
    reject diagnostic name calls.sail edit message
    reject "$1" direct.txt
    reject "$1" repeated
}
cat calls.sail calls.sail >repeated
case_check vector-length 35fbe4b43ec119ca2e1eb07e1c584c24ef820ea886558f9299e3ceb5d2e25ea5 25
case_check register 7a936d4e6ec82ee227353afff567104dd51aecd1484d3041c0abadc115127ebc 25
case_check lane 5c3e6e0a10944d606406f5e2de994f3dc6fd601dfda66ba5e81ebed4b73a743d 25
case_check matrix 01612190fe28d7210b191e9ce6284c2cd4981ef084f5e46f942dbd17ddf79e3d 29
case_check width a5ad0896675397b607ced4de52aac993aaa758a646177932c4955a3ee34f259c 33
case_check supplement 749bc1d19d50280a18b029bc1b66e553bf3b0e362b287efd8c2ddef97ea0387d 37
for edit in '1s/128/192/' 's/^0 0/1 0/' 's/^0 0/0 1/' 's/execute_unit 1 u/execute_unit 1 t/' \
    's/b8:0f/b8:100/' 's/b8:0f/b0:0/' 's/b1:1/b1:2/' 's/i128/iBad/' 's/eQ0/eQ!/' \
    's/ f t/ unknown t/' 's/b2048:/b2049:/' 's/execute_enum 3/execute_enum 4/' '1,2d'; do
    sed "$edit" direct.txt >bad
    reject calls metadata.json bad "$@"
done
# Ill-formed UTF-8 in an otherwise ignored probe must still fail.
sed '2s/other probe/!/' direct.txt | LC_ALL=C tr '!' '\377' > bad
reject calls metadata.json bad "$@"
sed 's/ADCLB/OTHER/' instrs64.sail >bad
reject calls metadata.json direct.txt bad instrs32.sail prelude.sail types.sail
cat types.sail types.sail >bad
reject calls metadata.json direct.txt instrs64.sail instrs32.sail prelude.sail bad
echo 'Matched typed declarations, six independent mutations and their line numbers. Rejected 40 changes.'
