#!/bin/sh
# Run the pinned batch selector proofs using trusted templates and fresh imports.
set -efu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 room|grouped (--image FILE | --archive DIR) --output NEW_DIRECTORY --lean-bin DIR [--objdump LLVM_OBJDUMP]"
}
invalid() { usage >&2; exit 2; }
case ${1-} in
    -h|--help) usage; exit 0 ;;
    room) module=RoomEntry ;;
    grouped) module=GroupedEntry ;;
    *) invalid ;;
esac
family=$1
shift
image='' archive='' output='' lean='' objdump='' emit=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --emit) emit=yes; shift; continue ;;
        --image|--archive|--output|--lean-bin|--objdump)
            test "$#" -ge 2 || invalid
            option=$1 value=$2
            case "$value" in --*) invalid ;; esac
            shift 2 ;;
        --image=*|--archive=*|--output=*|--lean-bin=*|--objdump=*)
            option=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case "$option" in
        --image) image=$value ;;
        --archive) archive=$value ;;
        --output) output=$value ;;
        --lean-bin) lean=$value ;;
        --objdump) objdump=$value ;;
    esac
done
if [ -n "$archive" ]; then
    test -z "$image" || invalid
    image=$archive/measure
fi
test -n "$image" && test -n "$output" || invalid
if [ "$emit" = yes ]; then
    # The multi-module drivers supply an existing, private build directory.
    test -z "$lean" && test -d "$output" || invalid
else
    test -n "$lean" || invalid
    lean=$(CDPATH='' cd -- "$lean" && pwd)
    mkdir -- "$output"
fi
if [ -z "$objdump" ]; then
    objdump=$(command -v llvm-objdump || xcrun --find llvm-objdump)
fi
case "$objdump" in
    /*) ;;
    */*) objdump=$PWD/$objdump ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
mkdir "$tmp/original" "$tmp/edited"
cat <"$image" >"$tmp/original/image"
if [ -n "${MACHO_IMAGE:-}" ]; then
    "$MACHO_IMAGE" index "$tmp/original/image" >"$tmp/index"
else
    sh "$here/../image.sh" index "$tmp/original/image" >"$tmp/index"
fi
bin=${MAKOTO_LLVM_BATCH:-}
if [ -z "$bin" ]; then
    cp -R "$here/llvm_batch/src" "$here/llvm_batch/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/llvm_batch
fi
case $bin in /*) ;; */*) bin=$PWD/$bin ;; esac
"$bin" entry-edit "$family" "$tmp/original/image" "$tmp/index" >"$tmp/edited/image"
symbol=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
disassemble() {
    # Grouped archives retain a path-independent LLVM header.
    if [ "$family" = grouped ]; then
        (cd "$1" && "$objdump" "--disassemble-symbols=$symbol" --print-imm-hex image)
    else
        "$objdump" "--disassemble-symbols=$symbol" --print-imm-hex "$1/image"
    fi
}
disassemble "$tmp/original" >"$output/$family-llvm.txt"
disassemble "$tmp/edited" >"$output/$family-changed.txt"
"$objdump" --version >"$tmp/llvm"
CDPATH='' cd -- "$output"
set -- "$family" "$tmp/original/image" "$tmp/index" "$family-llvm.txt" "$family-changed.txt" \
    "$here/$module.lean.in" "$tmp/llvm"
"$bin" entry-emit "$@" >"$tmp/entry"
tail -n +2 "$tmp/entry" >"$module.lean"
if [ "$emit" = yes ]; then
    head -n 1 "$tmp/entry"
    exit 0
fi

export LEAN_PATH="$PWD" PATH="$lean:$PATH"
for name in Batch Spec Decode Machine Instructions Headroom "$module"; do
    if [ "$name" != "$module" ]; then cp "$here/$name.lean" .; fi
    "$lean/lean" -j1 -s65536 -DautoImplicit=false -DwarningAsError=true \
        -o "$name.olean" "$name.lean" >"$name.log" 2>&1
    "$lean/leanchecker" "$name" >>"$name.log" 2>&1
done
"$lean/lean" --version >"$tmp/lean"
for name in Batch Spec Decode Machine Instructions Headroom; do
    cmp "$here/$name.lean" "$name.lean"
done
"$bin" entry-report "$@" "$tmp/lean" >"$tmp/report"
mv "$tmp/report" report.json
cat report.json
