#!/bin/sh
# Execute the Kagemusha modules with their original companion files. The
# driver checks observed results and makes no source proof claims.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(dirname "$0")
src=$here/../libraries/kagemusha/src
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-library.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

cp "$here/tests/library.mkt" "$tmp/main.mkt"
for module in kg_crc64 kg_refusal; do
    cp "$src/$module.mkt" "$src/$module.spec.mkt" "$tmp/"
done
sh "$here/input.sh" "$tmp" kg_crc64 kg_refusal > "$tmp/input.mkt"
"$compiler" < "$tmp/input.mkt" > "$tmp/library.c"
"${CC:-cc}" -std=c11 -O2 "$tmp/library.c" -o "$tmp/run"
"$tmp/run" || {
    status=$?
    printf 'Kagemusha execution failed with status %d (see toolchain/tests/library.mkt)\n' "$status" >&2
    exit "$status"
}
echo 'Kagemusha CRC-64 vectors, 12 refusal codes and invalid input checks passed'
