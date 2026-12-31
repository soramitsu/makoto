#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/ed25519"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ed25519-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:f3e76da43f7a4af46b50103df2563c0805059ecb53b51dd8d62383ea5ffbb62a\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/ed25519.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}

# A profile change cannot silently acquire newer proof rules.
sed 's|statements/3|statements/1|' "$here/ed25519.qualification" > "$tmp/old"
reject "$tmp/input" "$tmp/old" "version 1"
sed 's|statements/3|statements/2|' "$here/ed25519.qualification" > "$tmp/old"
reject "$tmp/input" "$tmp/old" "version 2"
sed 's/count 81/count 80/' "$here/ed25519.qualification" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "wrong count"
# The frame must be byte-identical to the resolved no-I/O library.
{ printf '#io01\n'; cat "$tmp/input"; } > "$tmp/io"
reject "$tmp/io" "$here/ed25519.qualification" "different I/O permissions"
# Change the nominal type, the initial fill and the expected byte.
# An additional assertion checks presence of a successful conversion.
sed 's/Signature/Components/g;s/255u8/7u8/g;s/ == 255;/ == 7;/g;/assert encoded == bytes/i\
    assert dynamic != None;
' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/3
input 3c3785b0fa8381e41b6c3c0f1ebf060a29da28fd4d839079368abe0d0dbc1711
statements 7c96afad9ca7915ecb568da0a82e2163a80096f556850891edf4ac46b2f3126c
count 82
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$here/ed25519.qualification" "alternate on original pin"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/3\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$here/ed25519.qualification" "$1 original pin"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse join 's/bytes\[32 + i\] = signature\.s\[i\];/bytes[32 + i] = signature.r[i];/g' \
    15ca866fa42c6192422d21c8b121016f6733245b17c692d7a21bd6210b0c24fb \
    0b2305e8984602eaad166b53f09679c5bf020a6f6d01e14eaa0b3578c48a8a15 81
refuse split 's/s\[i\] = bytes\[32 + i\];/s[i] = bytes[i];/g' \
    5a58a6f0f7f403aca40d659ca2fa4a2ffbac4828b535123bd6c61d362f4c2348 \
    5208aa2e42202bde59de6bf2c40ecd13e9f9c626dfe757d3ef15efce6fc442c2 80
refuse swap 's/Signature { r: r, s: s }/Signature { r: s, s: r }/g' \
    7dd5fa3d601922b7be51937009c7680c7db7fc840ed311f1ea26e73443cc4654 \
    0b6e6fffaa12a36ac7efcb8b7b08ba325b5b9b591fae0a114f6d7a8a7a2e3e3a 81
refuse size 's/if bytes\.len() != 64/if bytes.len() != 63/g' \
    2ca1d2f387f3bff90e4f5efdf3fc14b6d933c7f1e10640faf5b11d829337c2e9 \
    8e5d19f9a55a1166d29a25c71f8fefff0a9486f03359af4d86709c4b3ff0fccf 81
refuse step 's/i += 1;/i += 2;/g' \
    b08e4d5ec37c1b089ac58883f809e595b4405a0d26325cd365dc90f91e80cd0c \
    3fb2fbc383c30bb35d2f71a7cfdfc766adf69021ab2a43ad1e726c5a34b818b6 81
refuse tag 's/dynamic == Some(parsed)/dynamic == None/g' \
    070dec136a3c54018a313a20fbf4a05c69d97bc319a3581f4784aa7c1c3ba159 \
    89279159314d4e3d78b85a179c2e4463f3081a4e805fdc3827fbbb5c5a4decfe 81
refuse end 's/parsed\.s\[31\] == 255/parsed.s[31] == 254/g' \
    0ac3c63edbc4f53ad72b79d48e2108babeea46b520dc2cc3d74a2cbcbc334515 \
    9d52ebee238b857432dc6fd8dc96c0b79986e390048246147a3d61a3dc0eb473 81
refuse left 's/assert encoded == bytes/assert encoded != bytes/g' \
    38a14bff3d054fb085750494f75ecf36ae25aea2a603daa278a6e9277a5aca65 \
    61869930eb2edc21b4d4e67669440b090274bb9de0dd6d63263fa8e5ba84099e 81
refuse payload 's/sig\.s\[i\] == bytes\[32 + i\]/sig.s[i] == bytes[i]/g' \
    3d84bcd8faf373316318c4291623dbdbb3fcc4c8daec8dca8e33c9dd4e16f282 \
    69354df3ca4c31c633a55ac59ac0a508c4ac11f5f5b5f722ac485e419a37cb07 81
refuse absent 's/None => bytes\.len() != 64/None => bytes.len() == 64/g' \
    048ce0f70ac9e2bd9e3bf9e164c97bd7e7e45617a3c7faf5a0585bfef934af53 \
    1bf47a70ffbe0c94c1c82c6e7286cbff4063f03723ef0bac2fa306f68205856b 81
refuse last 's/assert a == None && b == None && c == None;/assert a == None \&\& b == None \&\& c != None;/g' \
    fa4138d5c48b2aa9afd67809c3775839672a52e14da12109dcf3160769c75d3e \
    07d3960ff9dc82c3bdc1bb9387c865220da0f938856d16130fd060b0db71933f 81
refuse inside 's/bytes\[32\] = 3;/bytes[32] = 4;/g' \
    ba07a4b7c02e854a436a7641a24a5774700bf3684577a3f05ca68ad6f40c33ab \
    1d95cd616e7d212158b6760e1688284e146cf2351a154f77538f41fad82cc498 81
echo 'Byte-array serialization statements and rebound rejection controls passed.'
