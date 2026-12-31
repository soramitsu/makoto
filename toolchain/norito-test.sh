#!/bin/sh
# Keep the original tests and all specification companions in their export order.
set -eu
package=${1:?supply the package driver}
checked=${2:?supply the checked compiler}
catalog=${3:?supply the catalog of pinned exports}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-norito.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
src=$catalog/norito
printf '%s\n' 'makoto-seed/1 sha256:cf80115954928f5ca94b3f9b54eb4a103f79296b40696b37312f4090b1f8b500' > "$tmp/pin"
"$package" lock "$src" > "$tmp/lock"
cmp "$tmp/pin" "$tmp/lock"
"$package" locked "$src" "$tmp/pin" > "$tmp/input"
[ "$(grep -c '^#\[test\]' "$tmp/input")" -eq 31 ]
[ "$(grep -c '^example ' "$tmp/input")" -eq 172 ]
"$package" build-locked "$src" "$tmp/pin" > "$tmp/seed.c"
"$checked" < "$tmp/input" > "$tmp/checked.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" -eq 172 ]
for mode in seed checked; do
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/$mode.c")" -eq 31 ]
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$tmp/$mode.c" -o "$tmp/run"
    "$tmp/run"
done
echo 'Norito, SHA-2 and SIMD UTF-8 passed all 31 tests in both modes and 172 checked examples.'
