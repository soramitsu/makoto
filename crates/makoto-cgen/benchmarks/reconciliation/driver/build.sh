#!/bin/sh
# Build the reconciliation driver around one compiled kernel object.
# usage: build.sh [--control] [--caller NAME] [--observe] [--second KERNEL.o]
#                 OUT KERNEL.o [C compiler flag...]
# --control stages an oracle with known errors. Its checks must fail.
# --caller stages one deliberate change to the bounded caller.
# --observe links the allocation, release and ARM64 frame observers.
# --second adds an arm whose exports carry the prefix "second_".
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../../.." && pwd -P)
usage() { sed -n '3,4s/^# //p' "$0" >&2; exit 2; }
oracle=oracle
change=
observe=
second=
while [ "$#" -gt 0 ]; do
    case $1 in
        --control) oracle=control ;;
        --caller) [ "$#" -ge 2 ] || usage; change=$2; shift ;;
        --observe) observe=$here/observer.c ;;
        --second) [ "$#" -ge 2 ] && [ -f "$2" ] || usage; second=$2; shift ;;
        --*) usage ;;
        *) break ;;
    esac
    shift
done
[ "$#" -ge 2 ] || usage
out=$1
kernel=$2
shift 2
[ -f "$kernel" ] || { echo "missing $kernel" >&2; exit 2; }
if [ -e "$out" ] || [ -L "$out" ]; then echo "$out already exists" >&2; exit 2; fi
compiler=${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed
[ -x "$compiler" ] || { echo "missing $compiler; run sh toolchain/bootstrap.sh --snapshot" >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/reconciliation-driver.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/src"
modules='corpus reference native port check mix trials cases release caller bounded schedule observe capture'
for name in main $modules; do cp "$here/$name.mkt" "$work/src/$name.mkt"; done
cp "$here/$oracle.mkt" "$work/src/oracle.mkt"

# Each change must match exactly one place in the caller.
edit() {
    [ "$(grep -cF "$1" "$here/caller.mkt")" -eq 1 ] || { echo "missing caller site: $1" >&2; exit 1; }
    OLD=$1 NEW=$2 awk '
        { at = index($0, ENVIRON["OLD"]) }
        at { $0 = substr($0, 1, at - 1) ENVIRON["NEW"] substr($0, at + length(ENVIRON["OLD"])) }
        { print }' "$here/caller.mkt" > "$work/src/caller.mkt"
}
case $change in
    '') ;;
    local_index) edit 'accepted: lo + got.accepted, code: got.code' 'accepted: got.accepted, code: got.code' ;;
    credited_refusal) edit 'accepted: lo + got.accepted, code: got.code' 'accepted: lo + got.accepted + 1, code: got.code' ;;
    lost_code) edit 'accepted: lo + got.accepted, code: got.code' 'accepted: lo + got.accepted, code: 0' ;;
    stale_column) edit '&mut c, hi - lo, hi - lo)' '&mut c, hi - lo, hi - lo - lo / width)' ;;
    later_read) edit 'assert got.accepted < hi - lo;' 'assert got.accepted < hi - lo; if hi < len { let extra = supply(&mut from, &rows, hi); }' ;;
    reversed) edit 'supply(&mut from, &rows, i)' 'supply(&mut from, &rows, lo + hi - 1 - i)' ;;
    *) echo "unknown caller change $change" >&2; exit 2 ;;
esac

# The module list and flags are fixed words.
# shellcheck disable=SC2086
sh "$root/toolchain/maintainer/reference-input.sh" "$work/src/main.mkt" "$work/stage" \
    bytes hex json little_endian byte_writer fs sha256 file_args decimal -- oracle $modules > "$work/input"
"$compiler" < "$work/input" > "$work/unbound.c"
awk -f "$here/bind.awk" "$work/unbound.c" > "$work/driver.c"
set -- -std=c11 -O3 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types -include "$here/host.h" "$@"
[ -z "$observe" ] || set -- "$@" -DOBSERVE
[ -z "$second" ] || set -- "$@" -DSECOND_KERNEL
# CC may hold a command with arguments, such as "zig cc -target ...".
# shellcheck disable=SC2086
${CC:-cc} "$@" "$work/driver.c" "$here/host.c" ${observe:+"$observe"} "$kernel" ${second:+"$second"} -o "$out"
