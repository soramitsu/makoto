#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_response, h1_bytes and h1_head. The other seven modules are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-response.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-response.qualification"
sed 's/^imports h1_response/through h1_response/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_response/imports h1_head/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's/    let l: i64 = status_line/    assert c <= end; let l: i64 = status_line/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/7
imports h1_response
input 7df9c453cc97f547ab049c3dfd57ddc1cbd1f4357ea6e894389c76255bd78f68
statements 0575c956c7139122b93a5d9a2abbb0cf83030fe12d22573853c9c70143bc0bb6
count 364
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/7\nimports h1_response\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse location '/^#file h1_response$/,/^#file h1_target$/s/head\[5\.\.6\]/head[4..5]/' \
    4afbb0eeb7f5472278d71c05b55ec996f227b050e67c549b4afc1f52a7b56eaf \
    58c78f494fb38adbe5e02fc16114c37599853eca7673626b1e2ccab1e59cf46f 363
refuse status 's/if code < 100 || code > 599/if code < 99 || code > 599/' \
    c61d4428850e7d2a50a66819c3b810569c2b899ccfced425d1074e82df5d83b2 \
    37b48f974754c2ba4a66bf2a630d02af141da442798443c42bdbda1b58d7be64 363
refuse reason 's/head\[2\] = s + 13;/head[2] = s + 12;/' \
    34296abcd098c701515ea3f882e1a382f1435aadfd2996c678bb541a9ad8d0f0 \
    caa963adcb530a6d32dad66aa51342bd30e8c224df1f94e8e87f3b641d577d7f 363
refuse not_status 's/head\[0\] = code;/head[0] = 0;/' \
    ccd2d396777762d66c82aa78f6b1db3f03e774afb52ba919744bd1c76cb50bb4 \
    e72198885fcbf1650e2ba087ed27c5720538412f78d02cf1eeb65700ffed0b8e 363

# The transitive dependency on h1_bytes through h1_head is required.
refuse unbound '/^use h1_bytes::is_field_byte;$/d' \
    750fdd8a675f4932dfde3d510465b6d97d9b778d781c57d6490c8f0402817d79 \
    558f3b515132bab154134cf87058d9d02425c780714c9515f2ef195634a60581 363
refuse wrong 's/^use h1_head::line_end;/use h1_bytes::line_end;/' \
    cf78f213a1c18fc13c542dca93ad14bdb1ccbbeaf7146fc42bb2e2ae366bef0a \
    558f3b515132bab154134cf87058d9d02425c780714c9515f2ef195634a60581 363
refuse cycle 's/^use h1_head::parse_fields;/use h1_response::parse_fields;/' \
    c4ee41dee3c63400e49eef3b3c869786766b90e5334039b9884872f9bd8622f9 \
    558f3b515132bab154134cf87058d9d02425c780714c9515f2ef195634a60581 363
echo 'HTTP/1 response import closure and mutation controls passed.'
