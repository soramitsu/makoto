#!/bin/sh
# Run the unchanged unit tests on pinned sources outside this checkout.
set -eu
catalog=${1:?expected a directory of pinned Makoto exports}
bin=${BIN:-target/toolchain}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linked.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
run_library() {
    package=$catalog/$1
    printf 'makoto-seed/1 sha256:%s\n' "$2" > "$work/pin"
    "$bin/makoto-package" lock "$package" > "$work/lock"
    cmp "$work/pin" "$work/lock"
    "$bin/makoto-package" locked "$package" "$work/pin" > "$work/input"
    "$bin/makoto-package" build-locked "$package" "$work/pin" > "$work/ordinary.c"
    "$bin/makoto-package" build-checked-locked "$package" "$work/pin" > "$work/checked.c"
    "$bin/makoto-checked" < "$work/input" > "$work/standalone.c"
    cmp "$work/checked.c" "$work/standalone.c"
    for mode in ordinary checked; do
        if [ "$1" = flate2 ] && [ "$mode" = checked ]; then
            test "$(grep -c '^m_bool admitted=1;' "$work/checked.c")" -eq 31
            test "$(grep -c '^f_[0-9][0-9]*_.*();$' "$work/checked.c")" -eq 3
        fi
        "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$work/$mode.c" -o "$work/tests"
        "$work/tests"
        echo "$1 $mode tests passed"
    done
}
run_library flate2 fa63fa7abb78c5de1f0a1dae4f03f76a4ac75944e3e42ba33180fc6a3a078229
run_library getrandom 448f206e8b81f371d079a931f60c78fc1428a60b300e66c95f99fd4c3fb15d03
run_library tempfile d5efff097a24e8c4d731729c24c664737a439fb6baf35879b70f0a58bbbd23b6
run_library tungstenite fb8ece1902ce7dc7251f793df5b70805b2406652f255f5ebf505647d42d83d9b
run_library unicode_ident 1680e9411ce22fff12f1ce4e51f06ead37ff78871f6fc376f8339ed1be1ab97a
run_library adler2 44db84364bad60c71d95d0b54148e8840bd6d23e22c35cc78e1c0a6ded3b8aea
run_library memchr 16ca895a6c18843528f5c7cd37ade95671a7365153b83a36f72646412c8390e7
run_library hex 374523a533eb5d638ece3e04443a2902028443dc21862604a96d9eb507fb99e4
run_library base64 e41ca6aab13cd1879682a62dd844cdb4f4361473a0c883f113bcaefc30efe0d9
sh "$(dirname "$0")/../enum-test.sh" \
    "$bin/makoto-seed" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../extended-test.sh" \
    "$bin/makoto-seed" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../records-test.sh" \
    "$bin/makoto-seed" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
for suite in utf8 word-array aggregate fixed64 nested io-compat projections record-result halfword constant model-array alias deep match named-length ciborium; do
    sh "$(dirname "$0")/../$suite-test.sh" \
        "$bin/makoto-seed" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
done
sh "$(dirname "$0")/../owner-test.sh" \
    "$bin/makoto-seed" "$bin/makoto-checked" "$bin/makoto-package" "$catalog"
sh "$(dirname "$0")/../h2-test.sh" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../word-replace-test.sh" "$bin/makoto-seed" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../index-vector-fields-test.sh" "$bin/makoto-seed" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../request-outcome-test.sh" "$bin/makoto-seed" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../offline-modules-test.sh" "$bin/makoto-seed" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../custody-test.sh" "$bin/makoto-seed" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../linear-files-test.sh" "$bin/makoto-seed" "$bin/makoto-checked" "$bin/makoto-package" "$catalog"
sh "$(dirname "$0")/../norito-test.sh" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../base32-test.sh" "$bin/makoto-seed" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../base32-proof-test.sh" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../serde-json-test.sh" "$bin/makoto-package" "$bin/makoto-checked" "$catalog"
sh "$(dirname "$0")/../aead-test.sh" "$bin/makoto-derive" "$bin/makoto-package" "$catalog/aead"
sh "$(dirname "$0")/../ctr-test.sh" "$bin/makoto-derive" "$bin/makoto-package" "$catalog/ctr"
for library in ed25519 sm4 polyval; do
    sh "$(dirname "$0")/../$library-proof-test.sh" "$bin/makoto-derive" "$bin/makoto-package" "$catalog/$library"
done
# This library has no native unit-test function. Exercise its public
# function on a proper subrange and verify that the neighbors survive.
pkg=$catalog/zeroize
printf '%s\n' 'makoto-seed/1 sha256:f48daf1f05363c7c417205bad2659d2dcff6336880f5b9784b3efa00d1f72ec3' > "$work/pin"
"$bin/makoto-package" locked "$pkg" "$work/pin" > "$work/stream"
cat > "$work/root" <<'MKT'
fn main() uses io {
    let mut data = [193u8; 19];
    let status = zeroize::bytes(&mut data[1..18]);
    assert status == 0;
    for i in 1..18 { assert data[i] == 0; }
    assert data[0] == 193 && data[18] == 193;
    let empty = zeroize::bytes(&mut data[2..2]);
    assert empty == 0;
}
MKT
grep -q '^fn main() {}$' "$work/stream"
sed -e "/^fn main() {}\$/r $work/root" -e '/^fn main() {}$/d' "$work/stream" > "$work/input"
for mode in seed checked; do
    "$bin/makoto-$mode" < "$work/input" > "$work/zeroize.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/zeroize.c" -o "$work/zeroize"
    "$work/zeroize"
    echo "zeroize $mode span tests passed"
done
