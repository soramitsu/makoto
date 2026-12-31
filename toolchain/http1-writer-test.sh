#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_writer, h1_framing, h1_fields and h1_bytes.
# The other six modules are bound by the input digest.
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
"$derive" qualified "$tmp/input" "$here/http1-writer.qualification"
"$derive" qualified "$tmp/input" "$here/http1-nine.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-writer.qualification"
sed 's/^imports h1_writer/through h1_writer/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_writer/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's@/11$@/10@' "$pin" > "$tmp/older"
reject "$tmp/input" "$tmp/older" "older profile"
sed 's@/11$@/011@' "$pin" > "$tmp/older"
reject "$tmp/input" "$tmp/older" "leading zero"
sed 's/\[52, 50, 0\], 0, 42) == 2;/[52, 51, 0], 0, 43) == 2;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/11
imports h1_writer
input a07e62feb2652d9bb0bb05f66bc00d1199434217712af4b34a8238ccfd6235f9
statements 6a87b206b5f95c2ce5f15cc3e829deb18494c0d76de8702ef6c51469a582cfe1
count 1299
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed example"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/11\nimports h1_writer\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse appended 's/vec_put(\[1\] => \[1, 2\], \[2\]) == true/vec_put([1] => [2, 1], [2]) == true/' \
    19c46b13e6b5096671429372bd848014eb6176fa0662d01d31bb44b50d4f413a \
    92a0a4ce8b65d77474515aac03e9bbedee4941f87205232ac8d68d474910a1fc 1299
refuse bound 's/assert width(18446744073709551615) == 20;/assert width(18446744073709551615) == 21;/' \
    6cbda84fb1ae861316485183dddd01462ea5b38f3e72fa576471a7f126a83b94 \
    00a4e3aa0fdc35e32a704d111e0ffaa0d94d5ba6af14a381a235575e7a6cbaf7 1299
refuse bounds 's/TARGET_BYTE\[target\[k\]/TARGET_BYTE[target[k + 1]/' \
    7ade73b849816054e6e77c9fea2db5e2257e4d8e633c7117d56b749481ea9e7f \
    1dae3b6da2c051eb27078dab54ac9338c3e696bc0d996f7cee885c6f684fe477 1301
refuse digit 's/d\[last\] = 48 + low;/d[last] = 47 + low;/' \
    3c492509bba0d96bc2a45a0a505bec66547a68710798c16e3a9821ecf8eba8a0 \
    d5cbe78a71bb64d03c6a831f81d306300613dc8c668c0ebdb0c683a53d0ff4ff 1299
refuse equation 's/if n < 10 { 1 } else { width(n \/ 10) + 1 }/if n < 10 { 2 } else { width(n \/ 10) + 1 }/' \
    36040acc8b065adf983d699433e0185e1ea119ab86e2b16879a2404c7377efca \
    fe66bdd3e9e90905180b34ea3e22a061c9f131a3cd0d4f495d13b3024eac3afb 1299
refuse frame 's/out\[pos + k\] = bytes\[k\];/out[pos + k] = 0;/' \
    8a25d59a08bea153b4e62df449a4e2604fa1f814c945d446d9cb89b9f9833773 \
    6347e5d1da99828090024f6ae2bae829263abfdf1e3040b46ae759c10b28c3e5 1298
refuse literal 's/\[52, 50, 0\], 0, 42) == 2;/[52, 51, 0], 0, 42) == 2;/' \
    beb12fa7c04cbc46222a7736b685c29c4d3840a744efcb6bcf60858e5622f42d \
    2d56a3642364fb3f4584832b29b5ebe54fa32b546ad904a5ca83227e499b1204 1299
refuse one 's/v = v \/ 16;/v = v \/ 1;/' \
    1498fd78e242e8e06d2e9884cc5a8372e2191a55ff4fd516f908f4ec974f3001 \
    a65ae760c14138313c7d9618e146bc38946cd3e299d8cee46b01c454732f0f13 1299
refuse reserve 's/reserve(\&mut out, bytes.len())/reserve(\&mut out, 0)/' \
    68ebe94ba294cf20f1d2b08f99bf643172aceb15084c65099629ce15ea27ebfd \
    0512e80eae7e480342db58403c0162354595d8d82b39c1a409a564aed5b5e32d 1299
refuse step 's/width_pos(n \/ 10);/width_pos(n \/ 1);/' \
    c3543d7ad2a7fcdaaf249f77533933da9c3a983ba291961cabe986de21256503 \
    6717e43fb93197700178898969c42f36b02cf3d440eeb0acc70940ee0fb50ad1 1299
echo 'HTTP/1 writer import closure and mutation controls passed.'
