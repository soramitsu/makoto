#!/bin/sh
# Compile the review tool against the checkout's standard modules. The
# older JSON scanner embedded in the seed resolver copies every prefix.
set -eu
test "$#" -eq 2 || test "$#" -eq 3 || exit 2
compiler=$1
out=$2
test ! -e "$out" && test ! -L "$out" || exit 2
tests=
if [ "$#" = 3 ]; then
    tests=$3
    test -n "$tests" && test "$tests" != "$out" && test ! -e "$tests" && test ! -L "$tests" || exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-identity.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../../maintainer/reference-input.sh" "$here/src/main.mkt" "$tmp/src" \
    bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 \
    file_args fs json_object json_text byte_index json_order file_buffer file_snapshot path \
    -- ids layout literals values blocks graph catalog steps validation vector_tests > "$tmp/in"
"$compiler" < "$tmp/in" > "$tmp/identity.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
build() {
    target=$1
    shift
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$tmp/identity.c" -o "$target"
}
build "$out" "$@"
if [ -n "$tests" ]; then build "$tests" "$@" -DMAKOTO_TEST; fi
