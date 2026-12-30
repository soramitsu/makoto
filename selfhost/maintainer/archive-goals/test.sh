#!/bin/sh
# Exercise the archive reader without importing the production verifier.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-$here/../../../target/selfhost}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/archive-goals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
driver=$bin/makoto-package
"$driver" lock "$here" > "$tmp/lock"
"$driver" locked "$here" "$tmp/lock" > "$tmp/input"
"$bin/makoto-seed" < "$tmp/input" > "$tmp/goals.c"
"$driver" build-locked "$here" "$tmp/lock" > "$tmp/locked.c"
cmp "$tmp/goals.c" "$tmp/locked.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types \
    "$tmp/goals.c" -o "$tmp/goals"

# Independently calculated with jq's tojson and shasum over the
# domain-separated bytes. Include all short JSON escapes except NUL,
# which is the archive's field separator.
printf 'δοκιμή\n\000one#test.1\000a \134\042quote\134\042\t→\n\001\b\f\r\000<u64 as Ord>::lt#test.2\000True\000' > "$tmp/sample"
cat > "$tmp/expected" <<'EXPECTED'
one#test.1 sha256:7998f5b0c1be94d1084eff88848b4603f263dc37f7683920714a773ca6f11116
<u64 as Ord>::lt#test.2 sha256:10870d63bf2c800eeb1b129128b87e8c4c8090dd1dcc99a38c0b78940ac1268e
EXPECTED
"$tmp/goals" "$tmp/sample" > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
printf 'defs\000' > "$tmp/no-claims"
"$tmp/goals" "$tmp/no-claims" > "$tmp/actual"
test ! -s "$tmp/actual"

reject() {
    rc=0
    "$tmp/goals" "$@" > "$tmp/actual" 2> "$tmp/err" || rc=$?
    test "$rc" -eq 1 && test -s "$tmp/err" && test ! -s "$tmp/actual" || {
        echo "Invalid archive was accepted, crashed or produced partial output" >&2
        exit 1
    }
}
reject
reject "$tmp/missing"
reject "$tmp/sample" "$tmp/sample"
for bad in '' 'defs' '\377\000' 'd\000x' 'd\000x\000' 'd\000x\000P' \
    'd\000\000P\000' 'd\000x\000\000' 'd\000x\tq\000P\000' 'd\000 x\000P\000' 'd\000x \000P\000' \
    'd\000x\000P\000x\000Q\000' 'd\000x\000P\000y\000Q' \
    'd\000x\000P\000\377\000Q\000' 'd\000x\000P\000y\000\377\000'
do
    printf '%b' "$bad" > "$tmp/bad"
    reject "$tmp/bad"
done
while test "$#" -gt 0; do
    test "$#" -ge 2 || { echo "Expected ARCHIVE IDS pairs" >&2; exit 2; }
    "$tmp/goals" "$1" > "$tmp/actual"
    cmp "$2" "$tmp/actual"
    shift 2
done
echo "Matched ordered goal hashes and rejected 18 invalid inputs without partial output."
