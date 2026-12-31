#!/bin/sh
# Build the package tool with the programs that it starts.
#   build.sh COMPILER NEW_DIRECTORY [PART ...]
# NEW_DIRECTORY gets bin/kamotsu, bin/makotoc and libexec/makoto. A PART is
# kamotsu, makotoc, proof-stage, core-emit-c, core-emit-metal, core-run,
# core-tests or makoto-lint. Without one all are built, JOBS of them at once
# (default 2). An existing program is an error, so a part can be added to a
# directory that has the others. kamotsu starts only the programs that it was
# built with, so it comes last and has to be built again after a change of
# another part.
set -eu
[ "$#" -ge 2 ] || { echo "usage: build.sh COMPILER NEW_DIRECTORY [PART ...]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
shift 2
[ "$#" -gt 0 ] || set -- proof-stage core-emit-c core-emit-metal core-run core-tests makoto-lint makotoc kamotsu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
bin=$out/bin
stages=$out/libexec/makoto
mkdir -p "$bin" "$stages"
[ -f "$stages/kernel.core.json" ] || cp formal/lean/audit/NativeProof/scalar_sources/fixture/core.json "$stages/kernel.core.json"

part() {
    case $1 in
        kamotsu) sh toolchain/commands/build.sh "$compiler" "$bin/kamotsu" "$stages" ;;
        proof-stage) sh toolchain/prove/build.sh "$compiler" "$stages/proof-stage" ;;
        core-emit-c) sh toolchain/cgen/build.sh "$compiler" "$stages/core-emit-c" ;;
        core-emit-metal) sh toolchain/cgen/build.sh "$compiler" "$stages/core-emit-metal" metal ;;
        makotoc) sh toolchain/commands/makotoc.sh "$compiler" "$bin/makotoc" ;;
        core-run) sh toolchain/interp/build.sh "$compiler" "$stages/core-run" ;;
        core-tests) sh toolchain/harness/build.sh "$compiler" "$stages/core-tests" ;;
        makoto-lint) sh toolchain/lint/build.sh "$compiler" "$stages/makoto-lint" ;;
        *) echo "build.sh: unknown part $1" >&2; exit 2 ;;
    esac
}

status=0
last=
for name do
    shift
    if [ "$name" = kamotsu ]; then last=1; else set -- "$@" "$name"; fi
done
while [ "$#" -gt 0 ]; do
    running=
    count=0
    while [ "$#" -gt 0 ] && [ "$count" -lt "${JOBS:-2}" ]; do
        part "$1" &
        running="$running $!"
        count=$((count + 1))
        shift
    done
    for process in $running; do wait "$process" || status=1; done
done
if [ "$status" = 0 ] && [ -n "$last" ]; then part kamotsu || status=1; fi
exit "$status"
