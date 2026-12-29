#!/bin/sh
# Host operations for a trusted local build only. The Makoto program
# authenticates every input and stages the model and observer hooks.
set -eu
test "$#" = 5
kind=$1 build=$2 request=$3 out=$4 gmp=$5
case $kind in epoch|transient|prefix|bank|gmp) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
if [ -z "${HEAP_CAPTURE:-}" ]; then
    mkdir "$work/tool"
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/tool/"
    "${KAMOTSU:-kamotsu}" --package "$work/tool" build >&2
    HEAP_CAPTURE=$work/tool/target/debug/heap_capture
fi
mkdir "$work/model"
"$HEAP_CAPTURE" stage "$kind" "$build" "$here/.." "$work/model" "$request" >/dev/null
gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
(
    cd "$work/model"
    clang -I "$gmp/include" -DHAVE_SETCONFIG -Dmalloc=sail_heap_alloc -Dfree=sail_heap_free \
        -Dcalloc=sail_heap_calloc -Drealloc=sail_heap_realloc -Dadd_int=original_add \
        -Dsub_int=original_sub -Dcopy_sail_int=original_copy -Dget_slice_int=original_slice \
        -O2 -c heap_sail.c
    clang -I "$gmp/include" -DHAVE_SETCONFIG -DMAKOTO_SAIL_TRACE -DMAKOTO_SAIL_CONTINUOUS \
        -O2 -o "$work/model/epoch-probe" vector_sail.c sail_heap_epoch.c heap_model.o \
        heap_sail.o heap_rts.o elf.o sail_failure.o -L "$gmp/lib" -lgmp -lz
)
if [ "$kind" = bank ]; then
    dd if="$work/model/epoch-probe" of="$work/text" bs=8192 count=1 2>/dev/null
    "$HEAP_CAPTURE" bank "$work/text" >"$work/bank.bin"
fi
mkdir -m 700 -- "$out"
mkdir -- "$out/0"
if [ "$kind" = bank ]; then cp "$work/bank.bin" "$out/bank.bin"; fi
(CDPATH='' cd -- "$out" && "$work/model/epoch-probe" <"$work/model/request")
