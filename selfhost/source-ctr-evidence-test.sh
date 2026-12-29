#!/bin/sh
# The range checker needs the premises about the quotient. The 32-bit
# OR appears in an earlier assignment and contributes no bit facts.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
issuer=${3:?expected makoto-reissue}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pkg=$here/source-pinned/ctr
pin=$here/source-pinned/ctr.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ctr.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
"$derive" library-inventory-v1 "$pkg" "$pin" > "$work/claims"
"$issuer" issue-library-v1 "$pin" "$work/claims" > "$work/wire"
[ "$(wc -l < "$work/wire")" -eq 26 ]
grep -F '"id":"ctr32_be::block_at#s32.overflow.1"' "$work/wire" | grep -Fq '"translation":"bounds","weights":[[1]]'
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
    [ "$code" = 1 ] && [ ! -s "$work/out" ] || exit 1
}
sed '21s/\[\[1\]\]/[[0]]/' "$work/wire" > "$work/bad"
reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/bad" --build

# Shifting by 23 instead of 24 admits the value 511 before the u8 cast.
# Regenerate the source log and archive and use the recomputed identities
# on all 26 receipts, including all seven changed propositions.
false_pkg=$work/false
mkdir "$false_pkg"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$false_pkg/"
sed 's/(next >> 24) as u8/(next >> 23) as u8/' "$pkg/src/ctr32_be.mkt" > "$false_pkg/src/ctr32_be.mkt"
cat > "$work/pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:04b698eeed2dca2fa275ca3c32b318b6cc63626c885fcfa89df387746eb3e1d9 sha256:3e53aea475efafdf333d9e8e545cab4c5797a9a5d4e92198aa2eb186b9c57b71 26
PIN
"$derive" library-inventory-v1 "$false_pkg" "$work/pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/pin" "$work/false.claims"
grep -Fq 'Cannot produce witness for ctr32_be::block_at#s32.overflow.1' "$work/err"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:bfeced466b9c53ef7d2224e523de44c1b4b3f97796dc0ed3a2f19668f561685b"/
20s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:f1d1dc12f6ad80c1303a495560484a5e0d0adb5245970192de900e5d745e4af5"/
21s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:3473ab2471e4cefd5e73fc8e43e438691562082af4a85b86c73bb0379cfca51a"/
22s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:16069a0292e6906ff8a6dea868e502d905a4bd028a7ced5db93f400c7a28771c"/
23s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:176c29e81489c666c571ed6486bdde114ef28ea4af9d26bb4b04f2955837f2de"/
24s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:e30aabbef29ee1d313f060360ea47b6592fec740b81f8b99ed312435793fbc33"/
25s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:b7409c9c9308c3c4ec5dc0525626bfd8e9dda30de14404718b3b7408e74d0c35"/
26s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:b879fa62e407dce9257b42525d61907eade255276ac1647cddab5c8e5ec006a6"/
' "$work/wire" > "$work/rebound"
reject "$derive" source-library-evidence-v1 "$false_pkg" "$work/pin" "$work/rebound" --build-checked
echo 'Replayed 26 CTR statements and refused the false quotient bound and a changed weight.'
