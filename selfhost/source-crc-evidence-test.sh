#!/bin/sh
# Exercise projection of integer records on the full 0.1 library. The
# pinned statement inventories come from independent Ukehi exports.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
issuer=${3:?expected makoto-reissue}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pkg=$here/source-pinned/crc32fast
pin=$here/source-pinned/crc32fast.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

reject() {
    rc=0
    "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ]; then
        printf 'Expected rejection without output for %s\n' "$*" >&2
        exit 1
    fi
}

claims=$work/claims
wire=$work/wire
"$derive" library-inventory-v1 "$pkg" "$pin" > "$claims"
[ "$(wc -c < "$claims")" -eq 162051 ]
"$issuer" issue-library-v1 "$pin" "$claims" > "$wire"
[ "$(wc -l < "$wire")" -eq 103 ]
[ "$(grep -Fc '"profile":"makoto-linear/4-library-record/1","proof":{' "$wire")" -eq 103 ]
[ "$(grep -Fc '"profile":"makoto-linear/4","translation":' "$wire")" -eq 103 ]
"$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" > "$work/result"
printf '103 pinned library proofs independently replayed.\n' | cmp - "$work/result"

"$driver" lock "$pkg" > "$work/lock"
for mode in build build-checked; do
    "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" "--$mode" > "$work/replayed.c"
    "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
    cmp "$work/replayed.c" "$work/plain.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/replayed.c" -o "$work/suite"
    "$work/suite"
done

# Distinguish the outer identity, projected identity and inner arithmetic.
reject "$issuer" issue-v1 "$pin" "$claims"
for edit in '1d' '103d' '4p' '1s|library-record/1|library-record/2|' \
    '1s/"goal":"sha256:./"goal":"sha256:0/' '1s/"goal":"sha256:./"goal":"sha256:0/2' \
    '1s/"base":"sha256:./"base":"sha256:0/2' '4s/"weights":\[\[1\]\]/"weights":[[0]]/' \
    '6s/"id":"crc32fast/"id":"changed/2' '103s/}$//' '1s/}$/,"extra":1}/'; do
    sed "$edit" "$wire" > "$work/change"
    if cmp -s "$wire" "$work/change"; then exit 1; fi
    reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/change" --build
done

# Offset 259 is the first numeric default, f_crc := (0 : Int).
# Recompute the archive digest for a different, unsupported instance.
cp "$claims" "$work/nonzero.claims"
printf '1' | dd of="$work/nonzero.claims" bs=1 seek=259 conv=notrunc 2>/dev/null
cat > "$work/nonzero.pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:d596f47df06958154f87e261a9c0c20499a6f10a12955c319a7c6b6243f0a5cd sha256:ab9a195c69fa6c6f0f8a6f355609aa8940d2004879e1c02ff37d071a86f26131 103
PIN
reject "$issuer" issue-library-v1 "$work/nonzero.pin" "$work/nonzero.claims"

# total_len returning zero omits the stored byte count. This source edit
# changes one ID and one statement. Rebind both proof layers, including
# the other 102 entries' bases. A plausible singleton cannot prove it.
mkdir "$work/false"
cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$work/false/"
sed 's/^    state\.bytes$/    0/' "$pkg/src/crc32fast.mkt" > "$work/false/src/crc32fast.mkt"
cat > "$work/false.pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:58bbba60f2d219b87d6cae515d0de112ff9b1c39521c1606367c3634400eeefe sha256:47e70033a14d4c9ea712494f46e42405ada01a8ae281ad481088c79fa4bc03f9 103
PIN
"$derive" library-inventory-v1 "$work/false" "$work/false.pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/false.pin" "$work/false.claims"
grep -Fq 'Cannot produce witness for crc32fast::total_len#s0.postcondition.1' "$work/err"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:d1fecd1512a7ec7bfba0517082b90f8591a7c4c3f6b467b966315e1b5aaa555f"/g
4s/total_len#s1/total_len#s0/g
4s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:ffef7251776ba343f8540c122fffb422d263625ed86169b74cae98be4838cf68"/
4s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:1145ff520cee187ed84450f338ad1a5d3638df79c81ecfdc50194066aee46857"/2
' "$wire" > "$work/rebound"
reject "$derive" source-library-evidence-v1 "$work/false" "$work/false.pin" "$work/rebound" --build-checked
echo 'Replayed 103 CRC32fast receipts and rejected changed proof layers and a rebound false postcondition.'
