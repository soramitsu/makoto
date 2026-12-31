#!/bin/sh
# Lower extracted listings to the tables that the retired readers wrote.
# Then change one line at a time and compare each table or refusal.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/semantics_images
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
refuse() {
    code=0
    "$reader" "$@" >partial 2>reason || code=$?
    test "$code" = 1 && test ! -s partial
}
cd "$tmp"
for name in model sail failure; do gzip -dc "$here/fixtures/$name.ll.gz" >"$name"; done

# Both digests come from the retired readers, on the same three listings.
check() {
    "$reader" extracted "$1" model sail failure >image
    test "$(jq -j .source image | digest)" = "$2"
    test "$(jq -cS .summary image | digest)" = "$3"
}
check bodies 7a527b3adfa30abdadf681df2dd012ee13d632dd9cd477a6bd7e853035586b10 \
    4cb6408ebf60099486bc68794c67dc2fe1344176efdd4273e40d3c2676a89ee9
check flags 978060698234abb0ce68957333beaa3eca01c8c5b44dfb26403e6c1b69cf2de9 \
    7e141afc73721acf66fc702a425ca58842f04240514b44fee6f50687ce102350

# An edit holds the listing, its first changed line, the number of removed
# lines and the new lines, counted from zero. The retired readers gave the
# digest of the changed table or the refusal.
cases=$here/fixtures/cases.json
jq -r '.[]|[.image,["model","sail","failure"][.edit[0]],.source//"-"]|@tsv' "$cases" >rows
n=0
while read -r mode from table; do
    jq -Rsj --argjson i "$n" --slurpfile c "$cases" '$c[0][$i].edit as $e | split("\n")
        | .[0:$e[1]]+$e[3]+.[$e[1]+$e[2]:] | join("\n")' "$from" >changed
    if cmp -s "$from" changed; then echo "case $n has no change" >&2; exit 1; fi
    case $from in
        model) set -- changed sail failure ;;
        sail) set -- model changed failure ;;
        *) set -- model sail changed ;;
    esac
    if [ "$table" = - ]; then
        refuse extracted "$mode" "$@" &&
        jq -r --argjson i "$n" '.[$i].refusal' "$cases" | cmp - reason
    else
        "$reader" extracted "$mode" "$@" >image &&
        test "$(jq -j .source image | digest)" = "$table"
    fi || { echo "case $n differs" >&2; exit 1; }
    n=$((n+1))
done <rows
test "$n" = "$(jq length "$cases")"
test "$n" -gt 0

# Only the three recorded listings pass with pins.
refuse pinned bodies model sail failure
grep -Fxq 'LLVM digest' reason
refuse extracted other model sail failure
refuse extracted bodies model sail
: >empty
refuse extracted bodies empty sail failure
grep -Fxq 'empty listing' reason
cat model model >twice
refuse extracted bodies twice sail failure
grep -q '^duplicate function ' reason
echo "Matched two images and $n changed listings."
