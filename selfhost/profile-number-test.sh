#!/bin/sh
# Check dispatch independently of proof success. An exact command with
# the right arity must attempt the absent file (1). An invalid command
# must fail usage (2) before opening any input.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-profile.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
expect() {
    status=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$status" ] || [ -s "$work/out" ]; then
        echo "Unexpected profile dispatch for $1 (status $rc)" >&2
        exit 1
    fi
}
for family in coverage replay; do
    top=163
    set -- "$work/missing" digest
    if [ "$family" = replay ]; then
        top=92
        set -- "$@" kernel base "$work/slots" evidence
    fi
    n=1
    while [ "$n" -le "$top" ]; do
        expect 1 "archive-$family-v$n" "$@"
        n=$((n + 1))
    done
    for suffix in '' 0 00 01 001 +1 -1 a1 '1 ' ' 1' '1.0' 1a "$n" 999 1000 18446744073709551617; do
        expect 2 "archive-$family-v$suffix" "$@"
    done
    expect 2 "archive-$family-v$top" "$@" extra
    expect 2 "archive-$family-v$top"
done
echo "All 255 revision names and 36 invalid dispatches passed."
