#!/bin/sh
# Handwritten C observer records. An ordinary projected file cannot reveal
# whether the same bytes were written by printf, fputs or putchar.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -z "${SUBMISSION_PLAN:-}" ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SUBMISSION_PLAN=$work/target/debug/submission_plan
fi
cd "$work"
: > A
printf 'T 1 0 1 2\n' > P
: > R
printf 'L 1 1 -\n' > T
: > L
printf 'p\000P\005\000T 1 0p\000P\005\000 1 2\np\000T\006\000L 1 1 s\000T\001\000-t\000T\001\000\n' > expected
"$SUBMISSION_PLAN" plan A P R T L | cmp - expected
printf '\000\001P\012\000T 1 0 1 2\n\001\377P\012\000T 1 0 1 2\n\000\377T\010\000L 1 1 -\n' > ranges
"$SUBMISSION_PLAN" expand ranges | cmp - expected
{
    printf 'p\003P\005\000T 1 0o\003P\005\000T 1 0'
    printf 'p\003P\005\000 1 2\no\003P\005\000 1 2\n'
    printf 'p\004T\006\000L 1 1 o\004T\006\000L 1 1 '
    printf 's\004T\001\000-o\004T\001\000-'
    printf 't\004T\001\000\no\004T\001\000\n'
} > trace
"$SUBMISSION_PLAN" check trace A P R T L
"$SUBMISSION_PLAN" controls trace A P R T L > count
printf '2\n' | cmp - count
reject() {
    if "$SUBMISSION_PLAN" "$@" > out 2> err || [ -s out ] || [ ! -s err ]; then
        echo "unexpected recipe acceptance" >&2
        exit 1
    fi
}
printf 's' > altered
tail -c +2 trace >> altered
reject check altered A P R T L
grep -qx 'wrong stdio primitive or call boundary' err
printf 'p\003P\001\020' > altered
reject check altered A P R T L
printf '\003\001P\012\000T 1 0 1 2\n' > altered
reject expand altered
printf 'L 1 1 -' > altered
reject plan A P R altered L
printf '! 1 1 -\n' > altered
reject plan A P R altered L
echo 'Matched write plans and incomplete lines. Rejected primitive and boundary edits, invalid records and malformed input.'
