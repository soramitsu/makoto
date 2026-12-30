#!/bin/sh
# Extract a small complete model and its runtime, then change one place at a
# time. The retired readers semantics_ir.py and semantics_bits.py gave every
# digest and refusal here. The functions are from generated Arm code.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/semantics_extract
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() { shasum -a 256 <"$1" | cut -c1-64; }
refuse() {
    code=0
    rm -f table
    "$reader" "$@" >partial 2>reason || code=$?
    test "$code" = 1 && test ! -s partial && test ! -e table
}
cd "$tmp"
mkdir model changed
for file in "$here/fixtures"/*.gz; do
    name=${file##*/}
    gzip -dc "$file" >"model/${name%.gz}"
done
matched() {
    rm -f table
    "$reader" "$1" extracted "$2" table >report &&
        test "$(digest table) $(digest report)" = "$3 $4"
}
matched flow model 6cf1133288c06778fa4b1bc7be8656dc6c475367fb92dd01f59ff3c69c7df813 \
    833e01b5e916744f8586246e197c88041d44b363bd3fb70ed6dd819f6089d78b
matched bits model 75852bd1e74b055487c339a5f30fe7c323eefd800df3f3df11144c29da329e39 \
    d285c1bc0202a34e75a1601e61952f852ce560316c8746f845cad0120894d17a

# The symbol table is the one whose digest the certificate reports.
"$reader" flow extracted model flow.bin >report
"$reader" symbols extracted model symbols >rows
test "$(digest symbols)" = "$(jq -r .symbols report)"
test "$(jq length rows)" = "$(($(wc -l <symbols)+1))"

# An edit holds the listing, its first changed line, the number of removed
# lines and the new lines, counted from zero.
cases=$here/fixtures/cases.json
jq -r '["armv9.ll","cJSON.c.ll","elf.c.ll","rts.c.ll","sail.c.ll","sail_config.c.ll","sail_failure.c.ll"] as $names
    | .[]|[.mode,$names[.edit[0]],.table//"-",.report//"-"]|@tsv' "$cases" >rows
n=0
while read -r mode from table report; do
    rm -rf changed
    mkdir changed
    ln model/* changed/
    rm "changed/$from"
    jq -Rsj --argjson i "$n" --slurpfile c "$cases" '$c[0][$i].edit as $e | split("\n")
        | .[0:$e[1]]+$e[3]+.[$e[1]+$e[2]:] | join("\n")' "model/$from" >"changed/$from"
    if cmp -s "model/$from" "changed/$from"; then echo "case $n has no change" >&2; exit 1; fi
    if [ "$table" = - ]; then
        refuse "$mode" extracted changed table &&
            jq -r --argjson i "$n" '.[$i].refusal' "$cases" | cmp - reason
    else matched "$mode" changed "$table" "$report"
    fi || { echo "case $n differs" >&2; exit 1; }
    n=$((n+1))
done <rows
test "$n" = "$(jq length "$cases")"
test "$n" -gt 0

# Only the listings of the qualified build pass with pins.
for mode in flow bits symbols; do
    refuse "$mode" pinned model table
    grep -Fxq 'different intermediate code armv9.ll' reason
done
refuse other extracted model table
refuse flow other model table
rm changed/sail.c.ll
refuse flow extracted changed table
echo "Matched the certificate, the bit primitives and $n changed listings."
finished=yes
