#!/bin/sh
# Build a private checked compiler for the Learn call only.
# build.sh SELF_HOSTED_COMPILER NEW_EXECUTABLE
set -eu
[ "$#" = 2 ] || exit 2
compiler=$1 out=$2
test ! -e "$out" && test ! -L "$out" || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-meter.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
verify() {
    if command -v sha256sum >/dev/null 2>&1; then sum=$(sha256sum < "$1")
    else sum=$(shasum -a 256 < "$1")
    fi
    if [ "${sum%% *}" != "$2" ]; then
        echo "Unexpected Learn measurement compiler input in $1" >&2
        exit 1
    fi
}
mkdir "$tmp/src"
cp "$host/src/"*.mkt "$tmp/src/"
set -- compiler statements expr storage scan modules symbols tokens number emit lex
sh "$host/input.sh" "$tmp/src" "$@" > "$tmp/input"
baseline=9180b61b35824b90002e2599a86a02edf9a39f8dc5ba7708709a9218ef1c2a54
grep -Fxq "input $baseline" "$host/seed.qualification"
verify "$tmp/input" "$baseline"

# Preserve the qualified reader for the original package. The measurement
# compiler can also handle the named constants admitted by the private reader.
(cd "$tmp/src" && patch -s -f -F 0 -p1 < "$host/maintainer/learner-examples/constants.patch")
sh "$host/input.sh" "$tmp/src" "$@" > "$tmp/wide"
verify "$tmp/wide" 72e8791829b4d1b1435b5330e9a5d535527af3c0d27910b4733fa7e96de6f30b
(cd "$tmp/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
cp "$here/decide.mkt" "$here/meter.mkt" "$tmp/src/"
sh "$host/input.sh" "$tmp/src" decide meter "$@" > "$tmp/linked"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$tmp/linked" > "$tmp/checked.input"
verify "$tmp/checked.input" 0fb4d7f90a96e903d5980081d4ea9b723a7d9f212f27938d64e72185057fbff1
"$compiler" < "$tmp/checked.input" > "$tmp/checked.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/checked.c" -o "$out"
