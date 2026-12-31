#!/bin/sh
# Compile the complete bigint library including its original companion
# and proof module. Check the example count before invoking the runner.
set -eu
bin=${BIN:-target/toolchain}
src=${1:-std/bigint}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bigint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

"$bin/makoto-package" lock "$src" > "$tmp/pin"
"$bin/makoto-package" locked "$src" "$tmp/pin" > "$tmp/input"
[ "$(grep -c '^example ' "$tmp/input")" -eq 15 ]
"$bin/makoto-package" build-locked "$src" "$tmp/pin" > "$tmp/ordinary.c"
"$bin/makoto-checked" < "$tmp/input" > "$tmp/checked.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" -eq 15 ]
for mode in ordinary checked; do
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/$mode.c" -o "$tmp/run"
    "$tmp/run"
done

# A false proposed decimal digit must fail the postcondition. Neither the
# example nor its verification should be lost during translation.
sed 's/admits Ok(\[50, 48, 55\]);/admits Ok([50, 48, 54]);/' "$tmp/input" > "$tmp/false"
if cmp -s "$tmp/false" "$tmp/input"; then exit 1; fi
"$bin/makoto-checked" < "$tmp/false" > "$tmp/false.c"
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/false.c" -o "$tmp/false-example"
status=0
"$tmp/false-example" 2> "$tmp/rejection" || status=$?
[ "$status" = 101 ]
grep -q 'Makoto runtime check failed' "$tmp/rejection"
echo 'bigint compiled in both modes, passed 15 examples and rejected the incorrect decimal digit.'
