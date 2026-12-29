#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || ! -d $1 ]]; then echo "usage: $0 STORE_DIR" >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd -P)
store=$(cd "$1" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/layout-check.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${LAYOUT_CASES:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export LAYOUT_CASES="$work/target/debug/layout_cases"
fi
bash "$here/check.sh" --release --store "$store" --export "$work/results"
cd "$work/results"
shasum -a 256 -c - <<'SHA'
ebf1ca6e0acb4ff5ef784e36fb1c21a053f7f3c369c8f9f6a7866bf6c2d4e4d6  ObservedLayouts.lean
c6b1eb5a60258fd6f2b3d5308d4bd26ee28fb7955110fa9750a02800497c0990  checked.c
718a2016419bca5f17f6be8327fe723c5c93d442244d7cce5307b4241bded4c0  core.json
e6273df2a84379de0cdc72164c831823e8f1eef07c4ba097fe7d16632d9663b5  layouts.json
0e00e13763f1d80d7603b032098dcc6109a8a450b35cad21ffede69958a12e39  main.mkt
c6b1eb5a60258fd6f2b3d5308d4bd26ee28fb7955110fa9750a02800497c0990  release.c
SHA
reject() {
    local rc=0
    "$LAYOUT_CASES" prepare >output 2>error || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fxq "$1" error
    test ! -f store.elements
}
cp "$store/core.json" store.json
sed 's/sizeof(mk_s6), _Alignof(mk_s6),/sizeof(mk_s6), _Alignof(uint8_t),/' "$store/process.c" >process.c
reject 'changed store type inventory or growth sites'
cp "$store/process.c" process.c
mv checked.c original.c
sed 's/sizeof(mk_unit), _Alignof(mk_unit),/sizeof(uint8_t), _Alignof(uint8_t),/' original.c >checked.c
reject 'changed source element or checked C growth site'
mv original.c checked.c
mv release.c original.c
sed 's/sizeof(mk_unit), _Alignof(mk_unit),/sizeof(mk_unit), _Alignof(uint8_t),/' original.c >release.c
reject 'changed release C growth site or type swap control'
