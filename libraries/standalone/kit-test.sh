#!/bin/sh
# Exercise a disposable copy. The verifier is built outside the kit.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 VERIFY_LIBRARIES EXTRACTED_KIT" >&2
    exit 2
fi
verify=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-library-kit.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
tree=$work/relocated
cp -R "$2" "$tree"
"$verify" "$tree" > "$work/out"
echo 'Verified 118 Makoto package locks.' | cmp - "$work/out"
reject() {
    rc=0
    "$verify" "$tree" > "$work/out" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -q 'differs from its reviewed source tree' "$work/err"
}
for file in roots.tsv locks/serde_urlencoded locale/Kamotsu.toml \
    original-x25519.toml libraries/x25519_dalek/Kamotsu.toml \
    libraries/kasumi_client/files/src/kc_files.mkt \
    libraries/iroha_pasta/tools/vesta.wasm libraries/iroha_json/LICENSE; do
    cp -p "$tree/$file" "$work/original"
    printf '!\n' >> "$tree/$file"
    reject
    mv "$work/original" "$tree/$file"
done
mv "$tree/locks/text" "$work/text"
reject
ln -s "$work/text" "$tree/locks/text"
reject
rm "$tree/locks/text"
mv "$work/text" "$tree/locks/"
touch "$tree/Cargo.toml"
reject
rm "$tree/Cargo.toml"
"$verify" "$tree"
echo 'Library kit relocation and eleven mutation checks passed.'
