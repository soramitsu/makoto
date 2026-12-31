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
cp -R "$host/src" "$tmp/src"
set -- compiler statements expr storage scan modules symbols tokens number emit lex
sh "$host/input.sh" "$tmp/src" "$@" > "$tmp/input"
baseline=d91738fb0ba49b08de7515c5c9962455c01385f0b92de7d8a6e5d2ea266fc8e2
grep -Fxq "input $baseline" "$host/seed.qualification"
verify "$tmp/input" "$baseline"

# Preserve the qualified reader for the original package. The measurement
# compiler can also handle the named constants admitted by the private reader.
(cd "$tmp/src" && patch -s -f -F 0 -p1 < "$host/maintainer/learner-examples/constants.patch")
sh "$host/input.sh" "$tmp/src" "$@" > "$tmp/wide"
verify "$tmp/wide" 27c1ffbcc73d003427d09c187792b83fcc41a00f886160ab04673139bf0a539e
(cd "$tmp/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
cp "$here/decide.mkt" "$here/meter.mkt" "$tmp/src/"
sh "$host/input.sh" "$tmp/src" decide meter "$@" > "$tmp/linked"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$tmp/linked" > "$tmp/checked.input"
verify "$tmp/checked.input" 0c2a7fdf763d5753768d0957e10c4800bff3a6fd0c34302407a71452da587360
"$compiler" < "$tmp/checked.input" > "$tmp/checked.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/checked.c" -o "$out"
