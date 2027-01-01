#!/bin/sh
# usage: sail_model.sh SNAPSHOT RUNTIME GMP NEW-DIR [trace|continuous]
# Compile the pinned Arm Sail model with its runtime and vector_sail.c. The
# program is NEW-DIR/sail-steps. "trace" also records the instructions and
# the bytes of every object, "continuous" runs all 33 segments in one
# process. SAIL_SNAPSHOT and STEP_CONTROLS name the two source readers.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: sail_model.sh SNAPSHOT RUNTIME GMP NEW-DIR [trace|continuous]' >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
[ "$#" = 4 ] || [ "$#" = 5 ] || usage
snapshot=$1 runtime=$2 gmp=$3 out=$4 observe=${5:-}
case $observe in ''|trace|continuous) ;; *) usage ;; esac
source=${SAIL_SNAPSHOT:?set SAIL_SNAPSHOT to the reader of the Arm sources}
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
gmp=$(CDPATH='' cd -- "$gmp" && pwd)
mkdir "$out"
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/ask_checker.sh"

# These three commands write files and print nothing. The compiler reads
# every file that they have to write.
"$source" snapshot "$snapshot" "$dir" || fail 'wrong Arm emulator snapshot'
gzip -dc "$dir/armv9.c.gz" >"$dir/generated"
"$source" model "$dir/generated" "$out" || fail 'wrong Arm model'
rm "$dir/generated" "$dir/armv9.c.gz"
"$source" runtime "$runtime" "$out"
{ [ -f "$here/vector_sail.c" ] && [ ! -L "$here/vector_sail.c" ] &&
    [ "$(wc -c <"$here/vector_sail.c")" -le 1048576 ]; } || fail 'invalid Sail adapter'
cp "$here/vector_sail.c" "$out/"
set --
if [ -n "$observe" ]; then
    controls=${STEP_CONTROLS:?set STEP_CONTROLS to the reader of the Sail runtime}
    cp "$here/vector_trace.h" "$out/"
    ask_checker "$controls" segmented "$out/rts.c" >"$dir/rts"
    cp "$dir/rts" "$out/rts.c"
    set -- -DMAKOTO_SAIL_TRACE
fi
if [ "$observe" = continuous ]; then
    cp "$here/vector_continuous.h" "$out/"
    set -- "$@" -DMAKOTO_SAIL_CONTINUOUS
fi
cd "$out"
clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c
clang -I "$gmp/include" -DHAVE_SETCONFIG "$@" -O2 -o sail-steps vector_sail.c armv9.o \
    elf.c rts.c sail.c sail_failure.c -L "$gmp/lib" -lgmp -lz
finished=yes
