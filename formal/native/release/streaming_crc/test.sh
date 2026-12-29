#!/bin/sh
# The small observation tests the renderer independently of Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/streaming_crc
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
printf '[0,0,16,264]' >layout
printf '{}' >core
# ADRP X12 addresses page zero. ADD X12, X12, #136 selects a table
# immediately following the 34 words, after a 16-byte file prefix.
printf '%0104d0c0000908c210291%0152d\n' 0 0 >body.hex
xxd -r -p body.hex >code
printf '0123456789abcdef' >prefix
for _ in 1 2 3 4 5 6 7 8; do printf 'abcdefghijklmnop'; done >table
cat prefix code table >image
render() {
    "$bin" "$1" "$2" "$3" core "$here/../streaming_range.lean.inc" \
        "$here/../streaming_range_loop.lean.inc" "$here/../streaming_range_entry.lean.inc" \
        "$here/Range.lean.inc" "$here/Report.json.in"
}
reject() {
    rc=0
    render "$@" >bad 2>errors || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid linked CRC range' errors
}
render layout code image >packet
jq -rj '.[0]' packet >source
jq -e '.[1].table==136 and .[1].words==34 and .[1].mutation_controls==
       {"upper_bound":28,"counter":100,"table_entry":256}' packet >/dev/null
for field in 'image image' 'core_routine core' 'function code' 'table table' 'source source'; do
    test "$(jq -r ".[1].${field% *}_sha256" packet)" = "$(shasum -a 256 "${field#* }" | cut -d' ' -f1)"
done
for change in '[0,0,16,263]' '[0,0,15,264]' '[0,0,16,265]' '[0,1,16,264]' \
    '[0,0,16]' '[0,0,18446744073709551615,264]'
do
    printf '%s' "$change" >edited
    reject edited code image
done
for change in 's/0c000090/0d000090/' 's/8c210291/8c210211/' \
    's/0c000090/ecfffff0/' 's/8c210291/8c250291/'
do
    sed "$change" body.hex | xxd -r -p >body
    cat prefix body table >changed
    reject layout body changed
done
printf 'junk' >>code
reject layout code image
echo 'Checked the linked table offset, five digests and 11 refusals.'
