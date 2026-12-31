#!/bin/sh
# Independent symbolic tests followed by calls from a checked Core image.
# Usage: sh contract-check.sh MAKOTO_SEED MAKOTOC
set -eu
test "$#" = 2 || exit 2
seed=$1
front=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-contracts.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$root/toolchain/maintainer/reference-input.sh" "$here/contract_check.mkt" "$tmp/src" \
    bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 \
    json_object json_text byte_index json_filter json_order -- bdd word values core_integer contract_ops \
    contract_places contract_id contracts contract_calls contract_tests > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/test.c"
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$tmp/test.c"
}
build -DMAKOTO_TEST -o "$tmp/tests"
"$tmp/tests"
build -o "$tmp/calls"
mkdir "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cp -R "$here/helpers" "$tmp/helpers"
emit() {
    "$front" emit-core --std "$tmp/std" "$tmp/helpers" > "$tmp/core"
}
emit
"$tmp/calls" < "$tmp/core"
# Remove the result equation from both helpers, leaving their code and
# mutable postconditions intact. The call, locals and log must stay put.
sed '/^    ensures result == x$/d' "$here/helpers/src/main.mkt" > "$tmp/helpers/src/main.mkt"
emit
"$tmp/calls" --pending < "$tmp/core"
rc=0
"$tmp/calls" < "$tmp/core" > "$tmp/out" 2> "$tmp/err" || rc=$?
test "$rc" = 1 && test ! -s "$tmp/out" || exit 1
grep -qxF 'unexpected helper summary or writeback' "$tmp/err"
echo 'Helper contract tests passed'
