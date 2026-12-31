#!/bin/sh
# Settle a small set of result files and the same set after one change. The
# expected rows and refusals come from the retired script.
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
    reader=$tmp/target/debug/runtime_runs
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
fixtures=$here/fixtures
cd "$tmp"
"$reader" files "$here/replay.json" >files

# settle RUNS: the plan gets the digests of these result files.
settle() {
    rm -rf runs
    mkdir runs
    : >pins
    while read -r name file; do
        jq -c --arg k "$name" '.[$k]' "$1" >"runs/$file"
        printf '%s %s\n' "$name" "$(digest <"runs/$file")" >>pins
    done <files
    jq --rawfile pins pins '($pins|split("\n")|map(select(.!="")|split(" ")|{key:.[0],value:.[1]})|from_entries) as $p
        |.runs|=map(.[1]=$p[.[0]])' "$here/replay.json" >plan
    code=0
    "$reader" executions plan runs >rows 2>reason || code=$?
}
settle "$fixtures/runs.json"
test "$code" = 0
# The recorded rows end with a line feed.
echo >>rows
cmp rows "$fixtures/rows.json"

n=0
total=$(jq length "$fixtures/cases.json")
while [ "$n" -lt "$total" ]; do
    jq -c --argjson i "$n" '.[$i]' "$fixtures/cases.json" >case
    jq -c --slurpfile c case '$c[0] as $c|if $c.value==null then delpaths([$c.path]) else setpath($c.path;$c.value) end' \
        "$fixtures/runs.json" >changed
    settle changed
    if [ "$(jq 'has("rows")' case)" = true ]; then
        echo >>rows
        if [ "$code" != 0 ] || [ "$(digest <rows)" != "$(jq -r .rows case)" ]; then
            echo "case $n differs" >&2
            exit 1
        fi
    else
        # The script had no reason of its own for a missing member. "own" is
        # the reason of this package.
        wanted=$(jq -r 'if .refusal=="" then .own//"" else .refusal end' case)
        if [ -z "$wanted" ] || [ "$code" != 1 ] || [ -s rows ] || [ ! -s reason ] || [ "$(cat reason)" != "$wanted" ]; then
            echo "case $n is not refused" >&2
            exit 1
        fi
    fi
    n=$((n+1))
done
test "$n" -gt 0

# refuse REASON ARGUMENT...
refuse() {
    wanted=$1
    shift
    code=0
    "$reader" "$@" >partial 2>reason || code=$?
    if [ "$code" != 1 ] || [ -s partial ] || [ "$(cat reason)" != "$wanted" ]; then
        echo "not refused: $wanted" >&2
        exit 1
    fi
}

# A result with other bytes than the plan and a missing one.
settle "$fixtures/runs.json"
echo >>runs/concrete-replay.json
refuse 'different result concrete/replay' executions plan runs
rm runs/concrete-replay.json
refuse 'missing result concrete/replay' executions plan runs

# Eight counters on a page and the first difference of two outputs.
printf '\001\000\000\000\000\000\000\000\002\001\000\000\000\000\000\000' >page
head -c 48 /dev/zero | tr '\000' '\377' >>page
"$reader" counts page >counts
jq -e '.calls==1 and .["clears a set bit"]==258 and .processes==18446744073709551615 and length==8' counts >/dev/null
printf abc >one
printf abd >two
: >empty
"$reader" same traffic one one >/dev/null
refuse 'traffic differs from the record at byte 2 of 3 (3 observed)' same traffic one two
refuse 'traffic differs from the record at byte 0 of 3 (0 observed)' same traffic one empty
# The start of a diagnostic, as the script printed the bytes.
printf 'a\t"\001\\\377\n' >text
[ "$("$reader" bytes text 120)" = "b'a\\t\"\\x01\\\\\\xff\\n'" ]
printf "it's" >text
[ "$("$reader" bytes text 3)" = 'b"it'"'"'"' ]
[ "$("$reader" bytes empty 120)" = "b''" ]
# The files of a run. A missing one counts as empty, a folder is refused.
mkdir run run/0
printf abc >run/0/pc.bin
printf '{"opening.bin":"","0/pc.bin":""}' >streams
"$reader" streams streams run >found
jq -e '.=={"0/pc.bin":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
    "opening.bin":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}' found >/dev/null
mkdir run/opening.bin
refuse 'unreadable stream opening.bin' streams streams run
echo '{}' >streams
refuse 'invalid run results' streams streams run
refuse 'invalid run results' streams missing run
refuse 'invalid run results' counts one
refuse 'invalid run results' counts missing
echo "Matched the rows and $n changed results."
finished=yes
