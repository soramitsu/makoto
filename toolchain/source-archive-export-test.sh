#!/bin/sh
# Compare complete declaration blocks, IDs and ordered statements with
# independent S0 inventory exports. This test does not establish proofs.
set -eu
export LC_ALL=C
if [ "$#" != 1 ] && [ "$#" != 4 ]; then
    echo "usage: $0 DERIVE [VERIFY_LIBRARIES EXTRACTED_KIT VERSION]" >&2
    exit 2
fi
d=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-export-archive.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

refuse() {
    want=$1
    shift
    rc=0
    "$d" export-archive-v1 "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$want" ] || [ -s "$work/out" ]; then
        echo "Expected $want and no archive for $*" >&2
        exit 1
    fi
}
check() {
    "$d" export-archive-v1 "$1" "$2" > "$work/out"
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$work/out")
    else hash=$(shasum -a 256 < "$work/out")
    fi
    test "sha256:${hash%% *}" = "$(cut -d' ' -f4 "$2")"
    test "$(tr -cd '\000' < "$work/out" | wc -c)" -eq "$((2 * $(cut -d' ' -f5 "$2") + 1))"
}

pkg=$pins/aead
pin=$pins/aead.pin
check "$pkg" "$pin"
for i in 3 4; do
    awk -v i="$i" '{$i="sha256:0000000000000000000000000000000000000000000000000000000000000000"; print}' "$pin" > "$work/wrong"
    refuse 1 "$pkg" "$work/wrong"
done
for edit in 's/ 54$/ 53/' 's/ 54$/ 054/' 's/v151/v152/' 's@archive/1@archive/01@' 'p'; do
    sed "$edit" "$pin" > "$work/wrong"
    refuse 1 "$pkg" "$work/wrong"
done
refuse 1 "$pkg" "$pins/clauses.pin"
refuse 2 "$pkg"
refuse 2 "$pkg" "$pin" --build
refuse 2 "$pkg" "$pin" --build-checked
cp -R "$pkg" "$work/changed"
echo '// altered source' >> "$work/changed/src/aead.mkt"
refuse 1 "$work/changed" "$pin"
echo 'Checked 54 statements and refused changed source, altered pins and build requests.'
if [ "$#" = 1 ]; then exit 0; fi
kit=$3
version=$4
case "$version" in
    26) expected=34; count=14688; bytes=56250206 ;;
    27) expected=36; count=16422; bytes=61357930 ;;
    28) expected=38; count=18566; bytes=71832570 ;;
    31|32|33|34|35|36|37|38|39|40|41|42|43|44|45|46|47|48|49|50|51|52|53|54|55|56|57|58|59|60|61|62|63|64|65|66|67|68|69|70|71) expected=40; count=21246; bytes=88023497 ;;
    *) exit 2 ;;
esac
"$2" "$kit"
seen=0
matched=0
claims=0
size=0
pin=$work/current
while read -r name lock goal total length; do
    seen=$((seen+1))
    printf 'makoto-seed/1 %s\n' "$lock" | cmp - "$kit/locks/$name"
    printf 'makoto-source-archive/%d archive-coverage-v%d %s %s %s\n' \
        "$version" "$((137 + 2*version))" "$lock" "$goal" "$total" > "$pin"
    pkg=$kit/libraries/$name
    case "$version/$name" in
        26/poly1305|26/chacha20poly1305|26/iroha_pasta|27/iroha_pasta|26/kaigi_zk|27/kaigi_zk|2?/ed25519_dalek|2?/x25519_dalek)
            refuse 1 "$pkg" "$pin"
            continue ;;
    esac
    check "$pkg" "$pin"
    test "$(wc -c < "$work/out")" -eq "$length"
    matched=$((matched+1))
    claims=$((claims+total))
    size=$((size+length))
done < "$pins/legacy-archives.tsv"
test "$seen" = 40
test "$matched" = "$expected"
test "$claims" = "$count"
test "$size" = "$bytes"
echo "Archive $version matched $matched/$seen legacy roots, $claims statements and $size bytes."
