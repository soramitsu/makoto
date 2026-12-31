#!/bin/sh
# The pinned XID binary search has a fixed u32 table, a guarded AND,
# and two independent examples of the fixed [u8; 3] version result.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
issuer=${3:?expected makoto-reissue}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pkg=$here/source-pinned/unicode_ident
pin=$here/source-pinned/unicode_ident.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-unicode.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
"$derive" library-inventory-v1 "$pkg" "$pin" > "$work/claims"
[ "$(wc -c < "$work/claims")" -eq 389001 ]
"$issuer" issue-library-v1 "$pin" "$work/claims" > "$work/wire"
[ "$(wc -l < "$work/wire")" -eq 50 ]
array='"profile":"makoto-linear/4-library-array/1","translation"'
[ "$(grep -Fc "$array:\"direct\"" "$work/wire")" -eq 8 ]
[ "$(grep -Fc "$array:\"contextual\"" "$work/wire")" -eq 4 ]
[ "$(grep -Fc "$array:\"bytes\",\"weights\":[[1]]}" "$work/wire")" -eq 2 ]
"$driver" lock "$pkg" > "$work/lock"
for mode in build build-checked; do
    "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/wire" "--$mode" > "$work/verified.c"
    "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
    cmp "$work/plain.c" "$work/verified.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/suite"
    "$work/suite"
done

reject() {
    code=0
    "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected refusal with no output from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

reject "$issuer" issue-v1 "$pin" "$work/claims"
for edit in 's|4-library-array/1|4|' 's|library-array/1|library-array/2|' \
    '/library-array/s/"direct"/"contextual"/' '/library-array/s/"contextual"/"direct"/' \
    '/library-array/s/"bytes"/"computed"/' '/"bytes"/s/\[\[1\]\]/[[0]]/' \
    '/"bytes"/s/\[\[1\]\]/[[2]]/' '/"bytes"/s/\[\[1\]\]/[[1],[1]]/' \
    '/#s26.postcondition/s/"weights":.*/"weights":[[1]]}/' \
    '/#s6.termination/s/"weights":.*/"weights":[[1]]}/'; do
    sed "$edit" "$work/wire" > "$work/changed"
    if cmp -s "$work/wire" "$work/changed"; then exit 1; fi
    reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/changed" --build
done

# With three mask bits the entry 263 at code 65 gives 7, exceeding
# the bound 3. Rebind all 50 base identities and the one changed
# goal and ensure the old arithmetic proof can no longer be used.
false_pkg=$work/false
mkdir "$false_pkg"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$false_pkg/"
sed 's/entries\[lo - 1\] \& 3/entries[lo - 1] \& 7/' "$pkg/src/xid_table.mkt" > "$false_pkg/src/xid_table.mkt"
cat > "$work/false.pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:2ed4fc720ce94f161ab59e1f855f2e466f2d4c30e7f35224330b07ab035b5362 sha256:b086f82ddcdec8489905440ca2d74a380b4b0361b7a8374674c4db855065834d 50
PIN
"$derive" library-inventory-v1 "$false_pkg" "$work/false.pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/false.pin" "$work/false.claims"
grep -Fq 'Cannot produce witness for xid_table::properties#s26.postcondition.1' "$work/err"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:7139436f928ddb2852818faa4640c1608fa8be62072a7c4f310c55e81b18845b"/
/#s26.postcondition/s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:caafd3624f6cc075c484a9ae226f53eea84c312bbef64497f28a11b3053d10c7"/
' "$work/wire" > "$work/rebound"
reject "$derive" source-library-evidence-v1 "$false_pkg" "$work/false.pin" "$work/rebound" --build-checked
echo 'Replayed 50 Unicode statements and refused the false mask bound and altered proof records.'
