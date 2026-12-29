#!/bin/sh
# Compile the continuous monitor in a fresh trusted step_replay work tree.
# No recorded inputs are used in this build.
set -eu
test "$#" = 2
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(CDPATH='' cd -- "$1" && pwd -P)
gmp=$(CDPATH='' cd -- "$2" && pwd -P)
if [ -z "${HEAP_SOURCES:-}" ]; then
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
    trap 'exit 1' HUP INT TERM
    dir=$(CDPATH='' cd -- "$dir" && pwd)
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    HEAP_SOURCES=$dir/target/debug/heap_sources
fi

"$HEAP_SOURCES" model "$work/armv9.c" >"$work/heap_model.c"
"$HEAP_SOURCES" header "$work/armv9.c" >"$work/sail_heap_data.h"
"$HEAP_SOURCES" arithmetic "$work/sail.c" >"$work/heap_sail.c"
"$HEAP_SOURCES" system "$work/rts.c" >"$work/heap_rts.c"
cp "$here/../sail_heap.h" "$here/../sail_heap.c" "$work/"

compile() {
    clang -I "$gmp/include" -DHAVE_SETCONFIG -Dmalloc=sail_heap_alloc -Dfree=sail_heap_free \
        -Dcalloc=sail_heap_calloc -Drealloc=sail_heap_realloc -c "$@"
}
cd "$work"
compile -O0 -w -Dmain=armv9main heap_model.c
compile -O2 heap_sail.c heap_rts.c elf.c sail_failure.c
clang -I "$gmp/include" -DHAVE_SETCONFIG -O2 -DMAKOTO_SAIL_TRACE -DMAKOTO_SAIL_CONTINUOUS \
    -o "$work/sail-steps" vector_sail.c sail_heap.c heap_model.o heap_sail.o heap_rts.o \
    elf.o sail_failure.o -L "$gmp/lib" -lgmp -lz
