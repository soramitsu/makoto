#!/bin/sh
# Run the repository's exact arithmetic checker through the experimental
# compiler. These are execution regressions, not proof or release evidence.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
kernel=$(dirname "$0")/../crates/kamotsu/src/native_proof/kernel.mkt
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-kernel.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# Check standalone translation before extending the source with test callers.
"$compiler" < "$kernel" > "$tmp/kernel.c"
"${CC:-cc}" -std=c11 -fsyntax-only "$tmp/kernel.c"
# Only the empty entry point is replaced in the temporary test input.
# Fail if the original checker stops using that entry point.
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ] || exit 1
sed '$d' "$kernel" > "$tmp/tests.mkt"
cat "$(dirname "$0")/tests/kernel.mkt" >> "$tmp/tests.mkt"
"$compiler" < "$tmp/tests.mkt" > "$tmp/tests.c"
"${CC:-cc}" -std=c11 -O2 "$tmp/tests.c" -o "$tmp/run"
"$tmp/run" || {
    status=$?
    printf 'Kernel execution failed with status %d\n' "$status" >&2
    exit "$status"
}
echo 'All 14 arithmetic kernel execution cases passed'
