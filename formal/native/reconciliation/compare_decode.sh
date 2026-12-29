#!/bin/sh
# Compare LLVM's disassembly with the independent Lean batch decoder.
# Use one private snapshot for the native image reader and LLVM. No inspected
# executable or archived source participates in running the audit.
set -efu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --image FILE --output NEW_DIRECTORY --lean-bin DIR [--objdump LLVM_OBJDUMP]"
}
invalid() { usage >&2; exit 2; }
image='' output='' lean='' objdump=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --image|--output|--lean-bin|--objdump)
            test "$#" -ge 2 || invalid
            option=$1 value=$2
            shift 2 ;;
        --image=*|--output=*|--lean-bin=*|--objdump=*)
            option=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    case "$option" in
        --image) image=$value ;;
        --output) output=$value ;;
        --lean-bin) lean=$value ;;
        --objdump) objdump=$value ;;
    esac
done
test -n "$image" && test -n "$output" && test -n "$lean" || invalid
if [ -z "$objdump" ]; then
    objdump=$(command -v llvm-objdump || xcrun --find llvm-objdump) || invalid
fi
lean=$(CDPATH='' cd -- "$lean" && pwd)
mkdir -- "$output"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cat <"$image" >"$tmp/image"
sh "$here/../image.sh" index "$tmp/image" >"$tmp/index"
cp -R "$here/llvm_batch/src" "$here/llvm_batch/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
bin=$tmp/target/debug/llvm_batch
"$bin" prepare "$tmp/image" "$tmp/index" >"$tmp/changed"
symbol=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
"$objdump" "--disassemble-symbols=$symbol" --print-imm-hex "$tmp/image" >"$output/llvm.txt"
"$objdump" "--disassemble-symbols=$symbol" --print-imm-hex "$tmp/changed" >"$output/changed.txt"
"$objdump" --version >"$tmp/llvm"
CDPATH='' cd -- "$output"
"$bin" claims "$tmp/image" "$tmp/index" llvm.txt changed.txt >Compare.lean
cp "$here/Decode.lean" .
export LEAN_PATH="$PWD" PATH="$lean:$PATH"
for module in Decode Compare; do
    "$lean/lean" -DwarningAsError=true -DautoImplicit=false -o "$module.olean" "$module.lean" >"$module.log" 2>&1
    "$lean/leanchecker" "$module" >>"$module.log" 2>&1
done
"$lean/lean" --version >"$tmp/lean"
cmp Decode.lean "$here/Decode.lean"
"$bin" report "$tmp/image" "$tmp/index" llvm.txt changed.txt Decode.lean Compare.lean \
    Decode.log Compare.log "$tmp/llvm" "$tmp/lean" >"$tmp/report"
mv "$tmp/report" report.json
cat report.json
