#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope ends at h1_request after h1_bytes and h1_head. The other seven modules are input-bound only.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/http1"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-http1-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:8137a7ba7e1249c59b2654a8af54dc68aafc875ee96f7364d0ad0fde5ca6bab4\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/http1-request.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-request.qualification"
sed 's/^through h1_request/through h1_head/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"
sed 's/^count .*/count 208/' "$pin" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "request statements missing"
sed 's|statements/7|statements/6|' "$pin" > "$tmp/v6"
reject "$tmp/input" "$tmp/v6" "prior profile"
sed 's/    let l: i64 = request_line/    assert p <= c; let l: i64 = request_line/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/7
through h1_request
input 112e34503d69ca4c0903c00ba8ce313b56590cf3d0af634492bded7a85816836
statements 30914051ee41d32da2bf42f604194b837b08c4f8ca0e67931f729413406ea73f
count 365
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/7\nthrough h1_request\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse no_advance 's/            found = true;/            found = false;/' \
    e838a23ff9bfa4b7f71246c8581fd6bd516c2635484d32133dfa02ddccc70bc4 \
    50ae0aead92e8a1ff8a2ce625545e4d0f3b50eed3558fe9118b74c6515ea1582 364
refuse reversed 's/end - p + (if found { 0 } else { 1 })/end - p + (if found { 1 } else { 0 })/' \
    05d180aca2da9ba761b01a8eba07b0024a0b21f909f52321707ad9e1d358e9ba \
    45347811bff647df20502b2ac0731608d3be68f09903195ca645f8f4749ff8c7 364
refuse write_location '/^#file h1_request$/,/^#file h1_fields$/s/head\[5\.\.6\]/head[4..5]/' \
    263a8dca0899afcf8137765101f047f58a498f0ad4e82fc25253b128246b4b5d \
    16b21ff524bf6f9741db3be4bc57b33b1ce40a838de554fd3b1c3caf41a461ac 364
refuse overrun '/^#file h1_request$/,/^#file h1_fields$/s/head\[5\.\.6\]/head[5..7]/' \
    3d98d4b6d7b836d6bb731904d6dc2f1ec1e74141057e2074e9f13b9559718c8f \
    aac41aa008497d7ec294628ba9e5c909253c26de8d5ffbd39de5cd46d543d29e 364
refuse suffix 's/ensures result > 0 ==> head\[4\] <= 1/ensures result > 0 ==> head[4] < 1/' \
    c76388c408d7f83f8c9ba409fb05dcb309999e5c74b066f7a74db2c5d0628e16 \
    991fd740ed810aee38763bdf9dff052417634c6eace12564f9489afc8cc0cb46 364
refuse distance 's/head\[3\] + 10 < result/head[3] + 14 < result/' \
    3a80da7d7298bb3b6f486fc1d99156e77f6c14dad35c9a63c862f563ec35d5ce \
    14aeaf1a715037bcd30c42d26df67a795777057969c37af49f443ddd7bc5a64f 364

# The public callee must be imported from its declaring module.
refuse missing '/^use h1_head::line_end;$/d' \
    4ba465b874aebcc5faae16485eab6c3bc32dbbdcc0717e8863562059c661f80c \
    422113a3db8fc47d5bd24c9f51b53a3bbd1f798730940ec3385f8ea8825070fe 364
refuse private 's/^pub fn parse_fields(/fn parse_fields(/' \
    9732da2775b5f28740d95162326941d7fe85372bf626941cbb1ab470d606e2c7 \
    422113a3db8fc47d5bd24c9f51b53a3bbd1f798730940ec3385f8ea8825070fe 364
refuse wrong 's/^use h1_head::parse_fields;/use h1_bytes::parse_fields;/' \
    868d8953a598d228ca9b710c2a1f1ded2c53329a4aaa9b1bfee585e1c16b9ddb \
    422113a3db8fc47d5bd24c9f51b53a3bbd1f798730940ec3385f8ea8825070fe 364
echo 'HTTP/1 source proofs through h1_request and mutation controls passed.'
