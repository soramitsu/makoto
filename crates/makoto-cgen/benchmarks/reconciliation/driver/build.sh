#!/bin/sh
# Build the reconciliation driver around one compiled kernel object.
# usage: build.sh [--control] OUT KERNEL.o [C compiler flag...]
# The control stages an oracle with known errors. Its checks must fail.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../../.." && pwd -P)
oracle=oracle
if [ "${1:-}" = --control ]; then oracle=control; shift; fi
[ "$#" -ge 2 ] || { echo 'usage: build.sh [--control] OUT KERNEL.o [C compiler flag...]' >&2; exit 2; }
out=$1
kernel=$2
shift 2
test -f "$kernel"
if [ -e "$out" ] || [ -L "$out" ]; then echo "$out already exists" >&2; exit 2; fi
compiler=${MAKOTO_TOOLS:-$root/target/selfhost}/makoto-seed
test -x "$compiler" || { echo "missing $compiler; run sh selfhost/bootstrap.sh --snapshot" >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/reconciliation-driver.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/src"
for name in main corpus reference native port check trials cases caller; do
    cp "$here/$name.mkt" "$work/src/$name.mkt"
done
cp "$here/$oracle.mkt" "$work/src/oracle.mkt"
sh "$root/selfhost/maintainer/reference-input.sh" "$work/src/main.mkt" "$work/stage" \
    bytes decimal fs file_args byte_writer sha256 csv \
    -- oracle corpus reference native port check trials cases caller > "$work/input"
"$compiler" < "$work/input" > "$work/unbound.c"
awk -f "$here/bind.awk" "$work/unbound.c" > "$work/driver.c"
${CC:-cc} -std=c11 -O3 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types -include "$here/host.h" "$@" \
    "$work/driver.c" "$here/host.c" "$kernel" -o "$out"
