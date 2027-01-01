#!/bin/sh
# test.sh SEED...: build the general compiler with each seed and run its tests.
# Every seed has to give the same translations. The compiler also translates itself, and the result repeats its own text.
set -eu
[ $# -gt 0 ] || { echo 'usage: test.sh SEED...' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
number=0
for seed do
    number=$((number + 1))
    sh "$here/build.sh" "$seed" "$work/general$number"
    "$work/general$number" < "$work/general1.in" > "$work/self$number.c"
    cmp "$work/self1.c" "$work/self$number.c"
done
cc -std=c11 -O1 -Werror=return-type "$work/self1.c" -o "$work/self"
"$work/self" < "$work/general1.in" | cmp - "$work/self1.c"
echo 'The compiler translates itself, and the result repeats the translation.'
failed=0
sh "$here/tests/verdicts.sh" "$work/self" "$here/tests/moves.txt" "$here/tests/loans.txt" "$here/tests/whole.txt" \
    "$here/tests/declarations.txt" > "$work/first" 2>&1 & first=$!
sh "$here/tests/verdicts.sh" "$work/self" "$here/tests/types.txt" "$here/tests/forms.txt" "$here/tests/examples.txt" > "$work/second" 2>&1 & second=$!
sh "$here/tests/runs.sh" "$work/self" "$here/tests/runs.txt" > "$work/third" 2>&1 || failed=1
wait "$first" || failed=1
wait "$second" || failed=1
sh "$here/tests/bytes.sh" "$work/self" > "$work/fourth" 2>&1 || failed=1
cat "$work/first" "$work/second" "$work/third" "$work/fourth"
exit "$failed"
