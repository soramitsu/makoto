#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/column_controls
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# Compare all inputs to the original generator. Exercise process diagnostics
# here without requiring the payment proof tree. Use column_tests.sh for Lean.
export LC_ALL=C
mkdir sources imports output statuses
for module in ColumnMemory RecordMemory ByteBatch; do
    cp "$here/../$module.lean" sources
    awk '{printf "%s\r\n",$0}' "sources/$module.lean" >"imports/$module.lean"
done
set -- sources imports output statuses
"$bin" prepare "$@" >plan
test "$(wc -l <plan)" -eq 24
test "$(cat output/*.lean | shasum -a 256 | cut -d' ' -f1)" = cc0171d860d7fed2fa88795392bd73995741d8005064644e32159bdf39c8b6ee
while IFS= read -r name; do
    case "$name" in
        Original*)
            echo 0 >"statuses/$name"
            printf 'accepted\n' >"output/$name.log" ;;
        *)
            echo 1 >"statuses/$name"
            printf 'note\r\n%s.lean:3:4: error: "expected" →\n' "$name" >"output/$name.log" ;;
    esac
done <plan
"$bin" report "$@" >actual
"$bin" archive sources imports output >saved
cmp actual saved
test "$(grep -c '"rejected": true' actual)" = 21
test "$(grep -c '"first_error": null' actual)" = 3
grep -Fq 'endian.lean:3:4: error: \"expected\" \u2192' actual
echo 0 >statuses/endian
refuse report "$@"
echo 1 >statuses/endian
cp output/endian.log first
for bad in 'Wrapper.lean:8:0: error: wrong file' 'endian.lean:2:1: error: import' 'unlocated: error: bad'; do
    cp first output/endian.log
    echo "$bad" >>output/endian.log
    refuse report "$@"
    grep -q 'unexpected import error for endian' log
    refuse archive sources imports output
done
: >output/endian.log
refuse report "$@"
cp first output/endian.log
printf '\n' >>output/endian.lean
refuse report "$@"
grep -q 'different generated source endian' log
mkdir other
printf '\n' >>imports/ColumnMemory.lean
refuse prepare sources imports other statuses
grep -q 'different proof source ColumnMemory' log
printf '\nb7 ++ b6 ++ b5\n' >>sources/ColumnMemory.lean
cp sources/ColumnMemory.lean imports
refuse prepare sources imports other statuses
grep -q 'changed proof anchor endian' log
echo 'Checked all 24 Lean sources, diagnostic locations and process outcomes'
