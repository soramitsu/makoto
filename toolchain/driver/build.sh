#!/bin/sh
# Build the package tool with the programs that it starts.
#   build.sh COMPILER NEW_DIRECTORY [PART ...]
# NEW_DIRECTORY gets bin/kamotsu, bin/makotoc and libexec/makoto. A PART is
# kamotsu, makotoc, proof-stage, core-emit-c, core-emit-metal, core-run,
# core-tests, makoto-lint, compat-stage or learn-minimize. Without one all are
# built, JOBS of them at once (default 2). An existing program is an error, so a part can be
# added to a directory that has the others. kamotsu starts only the programs that it was
# built with, so it comes last and has to be built again after a change of
# another part.
#
# For Windows $CC is toolchain/host/windows/cc, which names the C compiler that
# it uses. The programs then have the ending .exe. This works on Windows, in
# the shell of Git, and on another system with a compiler for Windows.
set -eu
[ "$#" -ge 2 ] || { echo "usage: build.sh COMPILER NEW_DIRECTORY [PART ...]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; [A-Za-z]:[/\\]*) cygpath -u -- "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
shift 2
[ "$#" -gt 0 ] || set -- proof-stage core-emit-c core-emit-metal core-run core-tests makoto-lint compat-stage learn-minimize makotoc kamotsu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
bin=$out/bin
stages=$out/libexec/makoto
mkdir -p "$bin" "$stages"
exe=
case $(printf '#ifdef _WIN32\nwindows\n#endif\n' | "${CC:-cc}" -E -x c -) in *windows*) exe=.exe ;; esac
[ -f "$stages/kernel.core.json" ] || cp formal/lean/audit/NativeProof/scalar_sources/fixture/core.json "$stages/kernel.core.json"

part() {
    case $1 in
        kamotsu) sh toolchain/commands/build.sh "$compiler" "$bin/kamotsu$exe" "$stages" ;;
        proof-stage) sh toolchain/prove/build.sh "$compiler" "$stages/proof-stage$exe" ;;
        core-emit-c) sh toolchain/cgen/build.sh "$compiler" "$stages/core-emit-c$exe" ;;
        core-emit-metal) sh toolchain/cgen/build.sh "$compiler" "$stages/core-emit-metal$exe" metal ;;
        makotoc) sh toolchain/commands/makotoc.sh "$compiler" "$bin/makotoc$exe" ;;
        core-run) sh toolchain/interp/build.sh "$compiler" "$stages/core-run$exe" ;;
        core-tests) sh toolchain/harness/build.sh "$compiler" "$stages/core-tests$exe" ;;
        makoto-lint) sh toolchain/lint/build.sh "$compiler" "$stages/makoto-lint$exe" ;;
        compat-stage) sh toolchain/driver/dr_compat_build.sh "$compiler" "$stages/compat-stage$exe" ;;
        learn-minimize) sh toolchain/learn/minimize_command/build.sh "$compiler" "$stages/learn-minimize$exe" ;;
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
