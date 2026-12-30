#!/usr/bin/env bash
# Rebuild all Lean imports from source, then verify the generated modules
# before publishing the report. Archived objects and programs never run.
set -euo pipefail
# shellcheck source=selector_sources.sh
source "$(dirname "$0")/selector_sources.sh"
usage() {
    echo 'usage: room_verify.sh --archive DIR --base DIR --carry DIR --payment DIR --tools DIR --output DIR --lean-bin DIR [--objdump FILE]'
    echo '       room_verify.sh --grouped --archive DIR --tools DIR --output DIR --lean-bin DIR [--objdump FILE]'
    echo '       room_verify.sh --adapter --archive DIR --output DIR --lean-bin DIR [--objdump FILE]'
}
bad() { usage >&2; exit 2; }
mode=room retained=''
case ${1:-} in
    --grouped|--adapter) mode=${1#--}; shift ;;
esac
archive='' tools='' out='' lean='' objdump='' original='' carry='' payment=''
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    arg=$2
    [[ $arg == /* ]] || arg=$PWD/$arg
    case $1 in
        --archive) archive=$arg ;;
        --base) original=$arg ;;
        --carry) carry=$arg ;;
        --payment) payment=$arg ;;
        --tools) tools=$arg ;;
        --output) out=$arg ;;
        --lean-bin) lean=$arg ;;
        --objdump) if [[ $2 == */* ]]; then objdump=$arg; else objdump=$2; fi ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive && $out && $lean && -x $lean/lean && -x $lean/leanchecker ]] || bad
if [[ $mode == room ]]; then
    [[ $original && $carry && $payment ]] || bad
else
    [[ ! $original && ! $carry && ! $payment ]] || bad
fi
if [[ $mode == adapter ]]; then [[ ! $tools ]] || bad; else [[ $tools ]] || bad; fi
[[ ! -e $out && ! -L $out ]] || bad
selector_init
mkdir "$out" "$work/room" "$work/grouped"
out=$(cd "$out" && pwd -P)
printf '%s' "$mode" >"$work/mode"
if [[ $mode == adapter ]]; then
    selection_adapter
else
    bundle=$work/releases
    mkdir "$bundle"
    if [[ $mode == room ]]; then
        private_copy "$original" "$bundle/run"
        private_copy "$carry" "$bundle/carry"
        private_copy "$payment" "$bundle/pay-run"
        private_copy "$archive" "$bundle/room-run"
    else
        for run in run carry pay-run room-run grouped-run; do
            private_copy "$archive/$run" "$bundle/$run"
        done
    fi
    archive=$bundle
    selection_suite "$mode" "$tools"
fi
"$checks" select-snapshot "$here" "$out" "$work" >"$work/order"
bash "$here/lean_schedule/compile.sh" "$work" "$out" "$lean" "$schedule" "$llvm" "$adapter"
"$checks" select-report "$here" "$out" "$work" >"$work/report"
cp "$work/report" "$out/report.json"
case $mode in
    adapter) echo "Checked 19 Lean modules. $(cat "$work/grouped/summary")" ;;
    grouped) echo "Checked 54 modules and 280 grouped ARM64 words. $out/report.json" ;;
    room) echo "Checked 39 modules from source and 290 ARM64 words. $out/report.json" ;;
esac
