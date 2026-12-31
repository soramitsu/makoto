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

printf 'makoto-seed/1 sha256:8137a7ba7e1249c59b2654a8af54dc68aafc875ee96f7364d0ad0fde5ca6bab4\n' > "$tmp/lock"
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
input 5bfbea1f1fda4ab7c04a0ea4f464fca407c8fcd8c2b9c93cead0999233fe9f24
statements 7b94402113e7e120bcbb79a91d338c35b2c60782360247da19e4cf0a288979ef
count 356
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
    4be5f52a1f313e767d76fc86ca346af40fda009d0e193d19551a0d2ba15ca222 \
    a0b80c9876fc0d65bf57cd2ffddcac2b57c9c3c2693e55e31416e84d3756bc1f 355
refuse status 's/if code < 100 || code > 599/if code < 99 || code > 599/' \
    b03a41d129ea391ac2786229ca53ce396dbe52d9db933239cde9dcef81928a8b \
    8960134727291ec7b5da808334d51b74caa9832bc530ee69a03f4238de0edc27 355
refuse reason 's/head\[2\] = s + 13;/head[2] = s + 12;/' \
    ee1cc1c477afea690bb9ce181acd133cfc6493ded95fcc413d3e60b1ba0e09f9 \
    98db3d0eb709eedba5eb14f9ca2b94aa115bcf936935bcba003faeba4237d520 355
refuse not_status 's/head\[0\] = code;/head[0] = 0;/' \
    41e9ebe7c371a1a24b6d15f36a248a1c02fa36a5a9eb4ca10acc4d9e78a60541 \
    d614d3df8e4ecc4d7038a8f1cff22c9f9680905f97ee48239a4a2055e40bb96d 355

# The transitive dependency on h1_bytes through h1_head is required.
refuse unbound '/^use h1_bytes::is_field_byte;$/d' \
    3d755be7488948bf90b55fa20dd84dc4dd58e8129cfc0d750ea1fa00c06535b1 \
    fdaf325d6df517e831ee37684acc12c6ec0dca1ebef67e6629ac668136fba3e3 355
refuse wrong 's/^use h1_head::line_end;/use h1_bytes::line_end;/' \
    ee725e17e39939890fc35766c0e59cfd7dcec9ee9df8a818492fb416d2f921b2 \
    fdaf325d6df517e831ee37684acc12c6ec0dca1ebef67e6629ac668136fba3e3 355
refuse cycle 's/^use h1_head::parse_fields;/use h1_response::parse_fields;/' \
    e3dbcce6b49fe72d8c439138d643521891d9ea89f517d6eec2f963689a8c2196 \
    fdaf325d6df517e831ee37684acc12c6ec0dca1ebef67e6629ac668136fba3e3 355
echo 'HTTP/1 response import closure and mutation controls passed.'
