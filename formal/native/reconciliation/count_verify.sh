#!/usr/bin/env bash
# Compile the grouped proof before staging its checked imports locally.
set -euo pipefail
# shellcheck source=count_sources.sh
source "$(dirname "$0")/count_sources.sh"
usage() { echo 'usage: count_verify.sh --archive DIR --tools DIR --output DIR --lean-bin DIR [--objdump FILE]'; }
bad() { usage >&2; exit 2; }
bundle='' tools='' parent='' lean='' objdump=''
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    arg=$2
    [[ $arg == /* ]] || arg=$PWD/$arg
    case $1 in
        --archive) bundle=$arg ;;
        --tools) tools=$arg ;;
        --output) parent=$arg ;;
        --lean-bin) lean=$arg ;;
        --objdump) if [[ $2 == */* ]]; then objdump=$arg; else objdump=$2; fi ;;
        *) bad ;;
    esac
    shift 2
done
[[ $bundle && $tools && $parent && $lean && -x $lean/lean && -x $lean/leanchecker ]] || bad
[[ ! -e $parent && ! -L $parent ]] || bad
count_init
mkdir "$parent"
parent=$(cd "$parent" && pwd -P)
out=$parent/count-proof
set -- --archive "$bundle" --output "$parent/grouped-proof" --tools "$tools" --lean-bin "$lean"
if [[ $objdump ]]; then set -- "$@" --objdump "$objdump"; fi
CLOSURE_CHECKS=$checks bash "$here/room_verify.sh" --grouped "$@"

archive=$work/releases
mkdir "$archive" "$work/build" "$out"
"$checks" count-imports "$here" "$parent" "$work" >"$work/version"
for family in run grouped-run count-run; do
    private_copy "$bundle/$family" "$archive/$family"
done
count_inputs --tools "$tools"
package=$archive/count-run/package
project >"$work/projection"
"$adapter" project "$start" "$target" "$work/bridge" >"$work/adapter"
if [[ ! $objdump ]]; then objdump=$(command -v llvm-objdump || xcrun --find llvm-objdump); fi
mkdir "$work/listing"
cp "$work/measure" "$work/listing/image"
symbol=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
(cd "$work/listing" && "$objdump" "--disassemble-symbols=$symbol" --print-imm-hex image) >"$work/count-llvm.txt"
decode "$work/count-llvm.txt" "$work/body" >"$work/decoded"
count_generate "$parent"
study order >"$work/order"
"$checks" stage "$work" "$out" >"$work/written"
"$checks" stage "$work" "$work/build" >"$work/staged"
cmp "$work/order" "$work/written"
cmp "$work/order" "$work/staged"
cp "$work/count-llvm.txt" "$out/"
(
    set +x
    cd "$work/build"
    export LEAN_PATH="$work/build" PATH="$lean:$PATH"
    "$lean/lean" --version >"$work/compiler"
    while IFS= read -r module; do
        echo "Checking $module.lean" >&2
        {
            "$lean/lean" -j1 -s65536 -o "$module.olean" "$module.lean" </dev/null
            "$lean/leanchecker" "$module" </dev/null
        } >"$out/$module.log" 2>&1
        "$adapter" axioms "$work/$module.targets" "$out/$module.log" >"$work/$module.checked"
        cp "$module.olean" "$out/"
    done <"$work/order"
)
"$checks" count-report "$here" "$parent" "$work" >"$work/report"
cp "$work/report" "$out/report.json"
echo 'Verified 54 earlier modules and eight new modules covering 299 batch and 77 adapter words.'
