#!/bin/sh
# Generate the cases of the retired script, change some lines of the
# expected output, and lower a compiled output to the table for Lean.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# macOS sh can leave with status 0 after an unset variable.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/runtime_mixed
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

# The digests are those of the retired script.
made() {
    "$reader" "$1" >"$1"
    test "$(digest <"$1")" = "$2"
}
made valid fb333dfbe7800340e47a7ac5af630f3615c20b9a756ab0ec1bfbb508dbf21788
made expected 880d842cdd32b3f72bd2c759d6a35ccff9d96eda15db301f7ab003ea30ce0c45
made outside 76056f98dac04bd3caa0000cac076093f86f38736fa0fe443feb0dd83ae5aa8d
made table c763292a734123db87249400b1faf45206402921ecbf5d512ece2dc91ed7c79c
"$reader" check expected | grep -Fxq 80000
"$reader" noticed expected | grep -Fxq '{}'

# Each case replaces lines of the expected output. The retired script
# gave the refusal and the number of wrong cases of each helper.
cases=$here/fixtures/cases.json
n=0
while [ "$n" -lt "$(jq length "$cases")" ]; do
    jq -r --argjson i "$n" '.[$i].lines[]|"\(.[0])\t\(.[1])"' "$cases" >edits
    awk -F '\t' 'NR==FNR { new[$1]=$2; next } FNR in new { print new[FNR]; next } { print }' edits expected >changed
    if cmp -s expected changed; then echo "case $n has no change" >&2; exit 1; fi
    refuse check changed
    jq -r --argjson i "$n" '.[$i].refusal' "$cases" | cmp - reason
    counts=$(jq -r --argjson i "$n" '.[$i].noticed' "$cases")
    if [ -z "$counts" ]; then
        # The script had no reason of its own for a malformed row.
        refuse noticed changed
        printf '%s\n' 'helper output rows' | cmp - reason
    else "$reader" noticed changed >counted; printf '%s\n' "$counts" | cmp - counted
    fi
    n=$((n+1))
done
test "$n" -gt 0

# Both outputs were printed by the test program on the repaired runtime.
for name in table outside; do gzip -dc "$here/fixtures/$name.gz" >"$name.output"; done
template=$here/RuntimeMixedRows.lean.in
"$reader" lean "$template" table.output outside.output >rows
test "$(digest <rows)" = 1280e1e7ef622bc7b17bbf35c5a5a36304040f5d9aebb309275f81b91091ba83
for line in 5 500; do
    awk -v n="$line" 'NR==n { $2 = $2 "1" } { print }' table.output >changed
    refuse lean "$template" changed outside.output
    grep -Fxq 'Lean table input' reason
done
echo "Matched four inputs, $n changed outputs and the Lean table."
finished=yes
