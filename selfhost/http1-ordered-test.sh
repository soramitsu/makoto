#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The first eight modules are checked. h1_writer and h1_cors are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-ordered.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-ordered.qualification"
sed 's/^through /imports /' "$pin" > "$tmp/changed"
reject "$tmp/input" "$tmp/changed" "wrong scope"
sed 's|/10$|/010|' "$pin" > "$tmp/changed"
reject "$tmp/input" "$tmp/changed" "noncanonical revision"
sed 's|/10$|/1|' "$pin" > "$tmp/changed"
reject "$tmp/input" "$tmp/changed" "truncated revision"
sed 's|/10$|/9|' "$pin" > "$tmp/changed"
reject "$tmp/input" "$tmp/changed" "different proof profile"
sed 's/^count 1678$/count 1677/' "$pin" > "$tmp/changed"
reject "$tmp/input" "$tmp/changed" "truncated inventory"
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/10
through h1_target
input 05a4183df74ed763e73a38b8f4282e22c93285d08cec181dac25629125cec1c7
statements 2e93b18ae912464629344cb088d7c8b60f6249b4fb6fdc24c2c798c22a13b010
count 1679
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "unbound assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/10\nthrough h1_target\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse reverse_predicate 's/FIELD_BYTE\[b\] == 1/FIELD_BYTE[b] == 0/' \
    aaee7b3df773a9eab6bb7ae6d330aab499d903ace122e35f853defec21735add \
    973750fed41b50ed6e2bb8512e9ba877c5e963bc3771799618c28f32426fe3f2 1678
refuse wrong_byte 's/line_end(\[65, 13, 10\], 0, 3, 8) == 1;/line_end([0, 13, 10], 0, 3, 8) == 1;/' \
    4b601bde3c74bdc4671a38a1a4dbe45e5425829d0d1714ec25e4b69b1a4cd0cd \
    5a7361058cf6b287a6bb139acfcdc7e9122ea4af524c024c837a2e018e521330 1678
refuse wrong_suffix 's/\[1, 2\]) != 2;/[1, 2]) != 1;/' \
    a42d886f214f4206b80e41517a0b1258f7a3c1c35dcf6214159c16bda2a29df2 \
    6b8af68b480c3136d35b886cceb4e3defb9fd352469a2004fb9d76b0ff51f708 1678
echo 'Eight-module HTTP/1 qualification and mutation controls passed.'
