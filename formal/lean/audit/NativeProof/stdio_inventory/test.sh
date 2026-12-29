#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/stdio-inventory.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${STDIO_INVENTORY:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    STDIO_INVENTORY=$work/target/debug/stdio_inventory
fi
reject() {
    local rc=0 reason=$1
    shift
    "$STDIO_INVENTORY" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

printf '#include "local_output_observe.c"\nint main(void) {\n    output_finish();\n    return 0;\n}\n' >"$work/driver"
printf 'int main(void) {\n    return 0;\n}\n' >"$work/expected"
"$STDIO_INVENTORY" strip "$work/driver" >"$work/out"
cmp "$work/expected" "$work/out"
printf 'output_record(file, &b, 1);\n' >"$work/observer"
printf 'e.id, e.address, e.size\n' >"$work/arena"
printf 'static FILE *plain_log;\nfopen("plain.search", mode);\n' >"$work/plain"
controls=("$work/observer" "$work/arena" "$work/plain" "$work/driver")
"$STDIO_INVENTORY" controls "${controls[@]}" >"$work/out"
(cd "$work" && printf '%s  out\n' '9128d4d16e3293a272b8014c6660bc1338de85059a8f0756bc92f10e989f69e5' | shasum -a 256 -c -)
printf 'output_record(file, &b, 1);\n' >>"$work/observer"
reject 'review local_output_observe.c control' controls "${controls[@]}"
rules=$here/observer_edges.jsonl
printf '[{"kind":"FunctionDecl","loc":{"file":"/tmp/foreign.h"}}]' >"$work/input"
reject 'unrecognized SDK header' source "$rules" "$work/input"
printf '[{"kind":"FunctionDecl","loc":{"file":"table_cases.c"},"inner":[{"kind":"AsmLabelAttr"}]}]' >"$work/input"
reject 'renamed local symbol' source "$rules" "$work/input"
printf '[]' >"$work/input"
reject 'wrong observer definitions' journal "$rules" "$work/input"
reject 'incomplete table fixture' source "$rules" "$work/input"
printf '[[["f","x.c",[]]],{}]' >"$work/before"
printf '[[["g","x.c",[]]],{}]' >"$work/after"
reject 'changed caller definitions' System "$work/before" "$work/after" "$work/arena"
printf '[[["f","x.c",[0]]],{}]' >"$work/after"
reject 'changed caller AST in f' System "$work/before" "$work/after" "$work/arena"
reject 'review direct stdio inventory' System "$work/before" "$work/before" "$work/arena"
reject 'wrong arena variant' Fresh "$work/before" "$work/before" "$work/arena"
echo 'Restored the driver, matched eight isolated edits and rejected nine controls.'
