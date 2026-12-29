#!/bin/sh
# The archive is the complete independently pinned 0.1 library, including
# its large list repetitions. Exercise both the raw and checked emitters.
set -eu
if [ "$#" != 3 ] && [ "$#" != 4 ]; then
    echo "usage: $0 DERIVE DRIVER ISSUER [PACKAGE]" >&2
    exit 2
fi
derive=$1
driver=$2
issuer=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pkg=${4:-$here/source-pinned/adler2}
pin=$here/source-pinned/adler2.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-adler.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
claims=$work/claims
wire=$work/wire
"$derive" library-inventory-v1 "$pkg" "$pin" > "$claims"
[ "$(wc -c < "$claims")" -eq 91919 ]
"$issuer" issue-library-v1 "$pin" "$claims" > "$wire"
[ "$(wc -l < "$wire")" -eq 69 ]
closed='"profile":"makoto-linear/4-library-closed/1","translation"'
[ "$(grep -Fc "$closed:\"expanded\",\"weights\":[[1]]}" "$wire")" -eq 5 ]
[ "$(grep -Fc "$closed:\"computed\",\"weights\":[[1]]}" "$wire")" -eq 2 ]
"$driver" lock "$pkg" > "$work/source.lock"
for mode in build build-checked; do
    "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" "--$mode" > "$work/program.c"
    "$driver" "$mode-locked" "$pkg" "$work/source.lock" > "$work/plain.c"
    cmp "$work/program.c" "$work/plain.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/program.c" -o "$work/suite"
    "$work/suite"
done

reject() {
    status=0
    "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected refusal with no output from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

reject "$issuer" issue-v1 "$pin" "$claims"
for edit in '/library-closed/s/\[\[1\]\]/[[0]]/' '/library-closed/s/\[\[1\]\]/[[2]]/' \
    's|library-closed/1|library-closed/2|' 's|4-library-closed/1|4|' \
    's/expanded/computed/' 's/computed/expanded/' '/library-closed/s/"goal":"sha256:./"goal":"sha256:f/'; do
    sed "$edit" "$wire" > "$work/changed"
    if cmp -s "$wire" "$work/changed"; then exit 1; fi
    reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/changed" --build
done

# With all identities rebound, the first result violates the original
# bound on the low residue. A guessed singleton must fail on replay.
mkdir "$work/false"
cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$work/false/"
sed 's/example update(1, b"Wiki") == 0x03da0195;/example update(1, b"Wiki") == 0xffffffff;/' \
    "$pkg/src/adler2.spec.mkt" > "$work/false/src/adler2.spec.mkt"
cat > "$work/false.pin" <<'PIN'
makoto-source-archive/2 archive-coverage-v152 sha256:43ceefc9602a23025a3b2e869ddd1d67f09767815ff9fb0a1af25152463050c4 sha256:9ed80f298bd88891b56d892169402b6d3948ed580593ed681ff4be6f29399075 69
PIN
"$derive" library-inventory-v1 "$work/false" "$work/false.pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/false.pin" "$work/false.claims"
echo 'Matched both locked builds and replayed 69 Adler statements, including seven library-only witnesses.'
