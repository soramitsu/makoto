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
baseline=336c185751fbc22148ed249f066a03c4efb17d30d2986a733584d7339afaccdc
grep -Fxq "input $baseline" "$host/seed.qualification"
verify "$tmp/input" "$baseline"

# Preserve the qualified reader for the original package. The measurement
# compiler can also handle the named constants admitted by the private reader.
(cd "$tmp/src" && patch -s -f -F 0 -p1 < "$host/maintainer/learner-examples/constants.patch")
sh "$host/input.sh" "$tmp/src" "$@" > "$tmp/wide"
verify "$tmp/wide" d0b8c8e161b0414747fc1b8b413cc55f6f9f33268e696f2405c05b5c58303410
(cd "$tmp/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
cp "$here/decide.mkt" "$here/meter.mkt" "$tmp/src/"
sh "$host/input.sh" "$tmp/src" decide meter "$@" > "$tmp/linked"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$tmp/linked" > "$tmp/checked.input"
verify "$tmp/checked.input" c8474b0aff50f6b17dda3dc25348613eb0af18e3f3646010bfaf0aac867f94f6
"$compiler" < "$tmp/checked.input" > "$tmp/checked.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/checked.c" -o "$out"
