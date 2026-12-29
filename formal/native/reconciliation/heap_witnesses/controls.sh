#!/bin/sh
# Observe the real command once for each independently generated change.
set -eu
bin=$1
work=$2
good=$work/good
bad=$work/bad
run=$work/run
mkdir "$good" "$bad" "$run" "$work/errors"
"$bin" fixtures "$good" "$bad" >/dev/null
i=0
reject() {
    dir=$work/trial-$i
    mkdir "$dir"
    rc=0
    "$bin" prepare "$1" "$2" "$dir" "$run" "$3" >"$dir/out" 2>"$work/errors/$i" || rc=$?
    test "$rc" = 1
    test ! -s "$dir/out"
    test -s "$work/errors/$i"
    i=$((i+1))
}
while [ "$i" -lt 32 ]; do reject "$bad/$i" 33 plain; done
for count in null false 1 20069981 '"33"' 33.0; do
    reject "$good/1" "$count" plain
done
reject "$good/0" 20069980 plain
for name in timeline single; do
    if [ "$name" = timeline ]; then data=$good/0; else data=$good/1; fi
    mkdir "$work/$name"
    "$bin" prepare "$data" 33 "$work/$name" "$run" plain >"$work/inputs"
    "$bin" "$name" "$work/inputs" "$data" "$work/$name/HeapObserved.lean"
done
ln -s "$good/1" "$run/other"
reject "$run/other" 33 plain
cp "$good/2" "$run/heap.bin"
cp "$good/3" "$run/opening.bin"
cp "$good/4" "$run/instructions.bin"
"$bin" prepare "$run/heap.bin" 2 "$run" "$run" first >"$work/inputs"
"$bin" first "$work/inputs" "$run/instructions.bin" "$run/HeapFirstData.lean"
dd if=/dev/zero of="$run/epoch.bin" bs=4864 count=1 2>/dev/null
reject "$run/heap.bin" 2 epoch
for key in 5 6 7 8 9 10; do
    cp "$good/$key" "$run/instructions.bin"
    reject "$run/heap.bin" 2 first
done
cp "$good/4" "$run/instructions.bin"
for key in 11 12; do
    cp "$good/$key" "$run/opening.bin"
    reject "$run/heap.bin" 2 first
done
"$bin" replies "$work/errors"
"$bin" probe >"$work/Probe.lean"
if [ -n "${MAKOTO_TEST_HEAP_LEAN:-}" ] && [ -n "${MAKOTO_TEST_LEAN_BIN:-}" ]; then
    modules=$(CDPATH='' cd -- "$MAKOTO_TEST_HEAP_LEAN" && pwd)
    tools=$(CDPATH='' cd -- "$MAKOTO_TEST_LEAN_BIN" && pwd)
    (cd "$work"; LEAN_PATH="$modules" "$tools/lean" -j1 -DwarningAsError=true Probe.lean)
fi
