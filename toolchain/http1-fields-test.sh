#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_fields and h1_bytes. The other eight modules are input-bound only.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/http1"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-http1-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:c01b703f22c06e189b50c5be2699d2050fe3c2f10cadf2f614684246a3cae5be\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/http1-fields.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-fields.qualification"
sed 's/^imports h1_fields/through h1_fields/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_fields/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's/let mut k: usize = s + 7;/assert s <= e; let mut k: usize = s + 7;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/9
imports h1_fields
input a19c986b2f27bb19d219a80912026b9bf96252d0fd698ea08898d1ae5397fc95
statements 68f7a2ffac11c21e45c35f200f8ed9c6a79bda6ef487e65a953dd6b0283f8a5d
count 484
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/9\nimports h1_fields\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse prefix 's/data\[s + 6\] == 32)/data[s + 6] == 33)/' \
    aa67351c50b0bd2dbcd43714ecfa4a16914c2fcf12510829cd302d5d46cb662a \
    beb9eeb41af26559516d85766f588fa838045fefbfe5c65c805ffc66f36a2ddb 483
refuse upper 's/33 <= data\[k\] \&\& data\[k\] <= 126/33 <= data[k] \&\& data[k] <= 125/' \
    aabaabec3097d436e171d294d5c6154f8682fe484b8706d4d72acccd5e5da79c \
    06ad8afdeec0d94cf47a4799cad531abeddbcfdb8752605df4bf3e527144dfaa 483
refuse lower 's/        if data\[k\] < 33/        if data[k] < 32/' \
    a4487c48cf1a76b3852de5e4112f934e1c2f958a020312591a6288b54d2c0205 \
    baa166791fe89f82c6eaa1624cfd0163d3f8614d4af157083dd8134ffc26a50f 483
refuse scaled '/^#file h1_fields$/,/^#/ s/invariant at == 4 \* k \&\& at <= fields.len()/invariant at == k \&\& at <= fields.len()/' \
    ae36482c871bd40fb65ef266e72f05e78f96c07e9623d99967c6c66b9db2c0dd \
    d4c5e45b88cf68fbdda4cbabf82234ba73c8465fa6bcd73b3b8582c6fb41bace 483
refuse wrong_start 's/114, 32, 120\], 0, 8) == 7;/114, 32, 120], 0, 8) == 8;/' \
    3f85a595e36f16c66767b2f322d41ffba69c03447d8a9fb7fa231ccc8cb8e94e \
    071532e906aaa49c18771eb9959a4ffd53f05fbf76b787b751d9a0bf55636221 483
refuse bad_byte 's/114, 32, 120\], 0, 8) == 7;/114, 32, 127], 0, 8) == 7;/' \
    15de53b5de5678c0c7bbe7d29ff1af86b01e48aa4486ef20f4f19a99ee25b425 \
    ddc69cd138e6740ed76c3dc8ceb805d6346f0d26b44b93e09eb47b03ceb19213 483
refuse cycle 's/visible_run(data, s + 7, e)/exact_bearer(data, s + 7, e)/' \
    cc537f87fa84e9e82387fb53650c4c643ffd9a55020bcb92c1ff600428bb3f66 \
    6c4c0454903afd9803141a36536049eec24b53514f37694f7c65899f42ee8499 483
refuse missing 's/^pub spec fn visible_run(/pub spec fn missing_run(/' \
    7f465ff128e78809dcd6fa1cbfe913e10df8e0c8b92d57b3b8494f8bc361e4af \
    6c4c0454903afd9803141a36536049eec24b53514f37694f7c65899f42ee8499 483
echo 'HTTP/1 fields import closure and mutation controls passed.'
