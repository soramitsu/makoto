#!/bin/sh
# Use the same framed Makoto input and C11 flags as the Learn studies.
set -eu
umask 077
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
usage() {
    echo "usage: $0 STUDY NEW_EXECUTABLE [tests]" >&2
    exit 2
}
[ "$#" = 2 ] || [ "$#" = 3 ] || usage
name=$1
out=$2
case "$name" in
    diophantine|earth-moon|elf-calculator|squares|ramsey|no-three|heesch|rule30|collatz) ;;
    *) usage ;;
esac
[ "$#" = 2 ] || [ "$3" = tests ] || usage
if [ -e "$out" ] || [ -L "$out" ]; then
    echo "refusing to replace $out" >&2
    exit 1
fi
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
if [ ! -x "$seed" ]; then
    echo "Build the snapshot with sh toolchain/bootstrap.sh --snapshot or set MAKOTO_SEED." >&2
    exit 1
fi
src=$root/examples/learn-$name/src
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prize.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$src/"*.mkt "$tmp/"
modules=$(sed -n 's/^mod \([a-z_0-9]*\);$/\1/p' "$tmp/main.mkt")
standard=binary64
case "$name" in
    elf-calculator|squares) standard="$standard bytes csv decimal fs" ;;
esac
for module in $modules; do
    case "$module" in
        real|point|history|pool|line|blocks|regions|schedule|early|later|projection|minimize)
            cp "$root/toolchain/learn/$module.mkt" "$tmp/" ;;
        *) test -f "$src/$module.mkt" || { echo "missing module $module" >&2; exit 1; } ;;
    esac
done
# Inputs are module names only, and order is significant to the seed.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" $standard -- $modules > "$tmp/input"
if [ -n "${MAKOTO_PRIZE_INPUT:-}" ]; then
    (set -C; cat "$tmp/input" > "$MAKOTO_PRIZE_INPUT")
fi
"$seed" < "$tmp/input" > "$tmp/study.c"
if [ "${3:-}" = tests ]; then set -- -DMAKOTO_TEST; else set --; fi
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/study.c" -o "$out"
