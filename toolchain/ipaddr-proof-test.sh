#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/ipaddr"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ipaddr-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:7d5f9f98d10362b1e0642eefe55171ed700f6ee5dc79bfa40d302d8b9c0e8660\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/ipaddr.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}

# A profile change cannot silently acquire newer proof rules.
sed 's|statements/2|statements/1|' "$here/ipaddr.qualification" > "$tmp/old"
reject "$tmp/input" "$tmp/old" "version 1"
sed 's/count 673/count 672/' "$here/ipaddr.qualification" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "wrong count"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/2\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$here/ipaddr.qualification" "$1 original pin"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse carry 's|+ o3) / 65536) % 256 == o1|+ o3) / 65536) % 256 == o2|' \
    c7c9204851a5ce4e601f6ae8304716294434877730edfd30cb8f0210a4b0cbb5 \
    b0d19e7573a3de9567a8f468195d46f9ed34cd31c57568347be3811a72f45123 673
refuse assembly 's|requires a % 256 == o3|requires a % 256 == o2|' \
    0d2c65828cb6b7352c133c9100a5a1eb3b7cf5e853dda54571621bee5ffe28dc \
    00d5e6c3a84b769baf7e60412e659700593763f4aa6df3ba0939f1ac823fb8c9 673
refuse access 's|o == t\[p] - 48|o == t[p] - 47|' \
    0000e3e1f1f2a5f773522a2dba462853ae2f476b8eb441dd7b0c9448302127cf \
    d6b911cbfd19197ee53f6073951fa6c4733278d031b1f5550a7f80131bc67d7c 673
refuse width 's|if o < 10 { 1 } else if o < 100|if o < 10 { 1 } else if o < 99|' \
    0068450c8fbef8fb06ada8bf4f42d61f2e7a73bb48a8947192c9938d0fb01865 \
    4e96075bdf7b12c8ed4cb36b38a48ac60eaf9da70af4ed138951c521890fdd9d 673
refuse example 's|\[49, 50, 55, 46, 48, 46, 48, 46, 49]) == Ip|[49, 50, 55, 46, 48, 46, 48, 46, 50]) == Ip|' \
    d5a143ac36305dfa74d241f11ac5df8fd808015551f37835cb5ec287d89ee5df \
    bc70a5007a0a55474b1bdac224f15e77fd38fc17b829602c684b7006ca0e79d1 673
refuse preserve 's|g\[k] = group_of(hi, lo, k);|g[k] = 65536;|' \
    0276d262db294da1abe01fa10ef87470d80fa766a0cd5b60552cac21d59ba7da \
    9ac20f5d3fd3da8c4a7d4c3c94dfbdf82c577a18ec01a6430dc248b47811e89f 672
refuse precondition 's|decimal_dec(t, p1 + 1, b\.len, b\.value)|decimal_dec(t, p1 + 1, b.len, c.value)|' \
    cffd323a5e0af390a9ae6308d46637a97bf8c6d62f85ee96f4fa9a04cd662fca \
    ab789d3ae50b3ed970fea22e1b8ce4126f0c323b2712192fc57a0a6cd8b38e6c 673
refuse bounds 's|n <= 5 \* a|n <= 4 * a|' \
    af35ad886290c5cdb8ec04d6b0dd49557f51f71612d4b9ca746d79b1b73ad258 \
    b45326fad7be8885d4f261942a797f89ec092a5ff65500fedba0a46a82f1f9b5 673
refuse propagation 's|text\.len() >= 2 && text\.len() <= MAX_TEXT|text.len() >= 3 \&\& text.len() <= MAX_TEXT|' \
    02903b8d57eded4643b913a08f81bafbeff8c25ebfd6e8a60adbfccfcaac2c3b \
    74dadf258b4d5fb202927d89e315b759f286e66f9916b39b35b2495cbb47295e 673
refuse frame 's|out\[i] = buf\[i];|out[n] = buf[i];|' \
    2c6a251261c70014d46cf645aed0960ea751bafdb9146ac2c784142274a42b91 \
    c6e4f5cacd02ffadd09bb4ba89a0d4960947b930af6e51f403a4651124f93bb4 673
echo 'IP address statements and 22 rejection controls passed.'
