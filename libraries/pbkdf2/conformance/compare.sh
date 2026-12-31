#!/bin/sh
# Compare PBKDF2-HMAC-SHA512 with archived output of Python's hashlib.
#   sh compare.sh [LIBRARIES]
# LIBRARIES holds hmac with its hmac_sha512 module, sha1 and sha2. The default is
# this checkout's libraries directory. BIN selects the Makoto tools.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pbkdf2.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
gzip -dc "$here/cases/lengths.gz" > "$work/expected"
if command -v sha256sum >/dev/null 2>&1; then sum=sha256sum; else sum='shasum -a 256'; fi
if [ "$($sum < "$work/expected" | cut -d ' ' -f 1)" != a88277de721547f14f481d603ff4e59e6676efc6a0b32266a826f3eee3baaa5d ]; then
    echo "The expected records differ from the pinned digest." >&2
    exit 1
fi
driver=$work/pbkdf2/conformance/lengths
mkdir -p "$driver" "$work/hmac" "$work/sha1" "$work/sha2"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/pbkdf2/"
cp -R "$here/lengths/Kamotsu.toml" "$here/lengths/src" "$driver/"
for name in hmac sha1 sha2; do
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$work/$name/"
done
set -- -std=c11 -O2 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$driver" > "$work/driver.c"
    "${CC:-cc}" "$@" "$work/driver.c" -o "$work/driver"
    "$work/driver" < /dev/null > "$work/results"
    # cmp names the first line that differs.
    cmp "$work/expected" "$work/results"
    echo "$build matched all $(wc -l < "$work/results" | tr -d ' ') records of hashlib.pbkdf2_hmac"
done
