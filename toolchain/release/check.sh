#!/bin/sh
# Check reviews, certificate assembly, publication and verification.
# usage: check.sh [COMPILER [PART ...]]   (default target/toolchain/makoto-seed)
# Each part builds and runs one program, so parts can run side by side. A call
# without PART runs all of them, JOBS at a time (default 2).
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
[ "$#" -eq 0 ] || shift
here=toolchain/release
parts="review core release publish driver"
if [ "$#" -eq 0 ]; then
    # shellcheck disable=SC2086
    printf '%s\n' $parts | xargs -n 1 -P "${JOBS:-2}" sh "$here/check.sh" "$compiler"
    exit
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/release-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
finish() { chmod -R u+rwx "$tmp"; rm -rf "$tmp"; }
trap finish EXIT
trap 'exit 1' HUP INT TERM
std="bytes byte_index decimal hex unicode json json_string utf8 fs path directory file_buffer little_endian byte_writer
    float_shortest binary64 sha256 file_snapshot file_args"
modules="toolchain/base/diag libraries/ed25519_dalek/src/ed25519_dalek libraries/curve25519_dalek/src/edwards
    libraries/ed25519/src/ed25519 libraries/sha2/src/sha512"
for m in toolchain/certify/cert_*.mkt "$here"/rel_*.mkt; do modules="$modules ${m%.mkt}"; done
fail() { echo "check.sh: $*" >&2; exit 1; }

tests() {
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$here/tests/$1.mkt" "$tmp/$1" --tests "$tmp/$1.tests" --std "$std" --host \
        -- $modules toolchain/certify/tests/cert_expect toolchain/certify/tests/cert_sample
    mkdir "$tmp/$1.work"
    cp "$here"/tests/core/*.json "$tmp/$1.work"
    (cd "$tmp/$1.work" && "$tmp/$1.tests") > "$tmp/$1.out" 2>&1 || { cat "$tmp/$1.out" >&2; fail "$1"; }
    [ ! -s "$tmp/$1.out" ] || { cat "$tmp/$1.out" >&2; fail "$1 is not silent"; }
    echo "release $1: $(grep -c '^#\[test\]' "$here/tests/$1.mkt") tests"
}

driver() {
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$tmp/release" --std "$std" --host -- $modules
    sh "$here/tests/review.sh" "$tmp/release" "$tmp/reviews"
    sh "$here/tests/assemble.sh" "$tmp/release" "$tmp/assembled"
    sh "$here/tests/release.sh" "$tmp/release" "$tmp/released"
    sh "$here/tests/verify.sh" "$tmp/release" "$tmp/verified"
}

for part do
    case " $parts " in *" $part "*) ;; *) fail "no part $part" ;; esac
    if [ "$part" = driver ]; then driver; else tests "$part"; fi
done
