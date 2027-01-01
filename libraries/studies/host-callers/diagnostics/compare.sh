#!/bin/sh
# Compare functions of a pinned export with their expected results.
#   sh compare.sh PROGRAM EXPORT
# comparisons.tsv names the exports of each program, the SHA-256 of its
# cases and every output line. A program with a tests line instead runs all
# linked tests and examples. BIN selects the Makoto tools. PROGRAMS may
# name a directory with programs from an earlier build. The answers count only
# if contract_control, built the same way, stops at its false contract.
set -eu
if [ "$#" -ne 2 ]; then
    echo "usage: $0 PROGRAM EXPORT" >&2
    exit 2
fi
name=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
export=$(CDPATH='' cd "$2" && pwd -P)
BIN=${BIN:-"$here/../../../../target/toolchain"}
export BIN
field() {
    awk -F '\t' -v name="$name" -v key="$1" '$1 == name && $2 == key { print $3 }' "$here/comparisons.tsv"
}
if [ -z "$(field output)$(field tests)" ]; then
    echo "Unknown comparison $name." >&2
    exit 2
fi
root=
for package in $(field export); do
    [ ! -d "$export/$package" ] || root=$package
done
if [ -z "$root" ]; then
    echo "$name needs an export of: $(field export)." >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-comparison.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
printf 'Source lock %s\n' "$("$BIN/makoto-package" lock "$export/$root" | shasum -a 256 | cut -d ' ' -f 1)"
program() {
    if [ -n "${PROGRAMS-}" ] && [ -x "$PROGRAMS/$1" ]; then
        cp "$PROGRAMS/$1" "$work/$1"
        [ ! -f "$PROGRAMS/$1.tests" ] || cp "$PROGRAMS/$1.tests" "$work/"
    else
        sh "$here/build.sh" "$1" "$2" "$work/$1"
    fi
}
: > "$work/cases"
digest=$(field cases)
if [ -n "$digest" ]; then
    if [ -f "$here/cases/$name.txt.gz" ]; then
        gzip -dc "$here/cases/$name.txt.gz" > "$work/cases"
    else
        program "${name}_cases" -
        "$work/${name}_cases" > "$work/cases"
    fi
    if [ "$(shasum -a 256 < "$work/cases" | cut -d ' ' -f 1)" != "$digest" ]; then
        echo "The cases of $name have changed." >&2
        exit 1
    fi
fi
program contract_control -
status=0
"$work/contract_control" > "$work/control" 2>&1 || status=$?
if [ "$status" = 0 ] || [ "$(cat "$work/control")" != "Makoto runtime check failed" ]; then
    echo "The contracts are not enforced." >&2
    exit 1
fi
if [ -n "$(field tests)" ]; then
    # Only a program without cases has a test build.
    TESTS=1
    export TESTS
    program "$name" "$export"
    # The transport tests need no peer. Deny any connection where the system can.
    if command -v sandbox-exec > /dev/null 2>&1; then
        sandbox-exec -p "(version 1) (allow default) (deny network*)" "$work/$name" > /dev/null
    else
        "$work/$name" > /dev/null
    fi
    cat "$work/$name.tests" > "$work/output"
else
    program "$name" "$export"
    "$work/$name" < "$work/cases" > "$work/output"
fi
{ field tests; field output; } > "$work/expected"
if ! diff "$work/expected" "$work/output" >&2; then
    echo "Unexpected comparison counts for $name." >&2
    exit 1
fi
cat "$work/output"
