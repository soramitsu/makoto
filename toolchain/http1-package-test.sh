#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The through scope ends at the final module. All ten modules are covered.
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
"$derive" qualified "$tmp/input" "$here/http1-package.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-package.qualification"
sed 's/^through h1_cors/imports h1_cors/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "only CORS dependencies"
sed 's/^through h1_cors/through h1_writer/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "missing final module"
sed 's@/12$@/11@' "$pin" > "$tmp/older"
reject "$tmp/input" "$tmp/older" "older profile"
sed 's@/12$@/012@' "$pin" > "$tmp/older"
reject "$tmp/input" "$tmp/older" "leading zero"
sed 's/cors_origin_allowed(\[104, 44, 32, 107\], false, \[107\], 0, 1) == true;/cors_origin_allowed([104, 44, 32, 108], false, [108], 0, 1) == true;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/12
through h1_cors
input f3aa0967de548df04f4fbf9e0767a54244657d37428d197d7c354c13b8917ace
statements 063186ed9c92f02a80b697c156d27760219b28db2ba3e25ea9008490fd3a51ae
count 2869
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed example"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/12\nthrough h1_cors\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse recursive_domain 's/if a <= 0 {/if a < 0 {/' \
    256ec13b8918e4a21959e580be303f49afc5bfb4fb09cbb56358aeee5eb03c8a \
    13b2354e1b641bd4ce702216778045bd99ec87a2666885c7d4b84f074f60fba3 2869
refuse wrong_bound 's/if a < m - 1 {/if a < m - 2 {/' \
    6f0fc22b7b3441a19c15d5a9a4cbb73a4a313e723ab2442381465255e9af8a21 \
    2dbff35da62c834fcd1556636653645669395744a1dc8832908c9f4a43b40250 2869
refuse wrong_equality 's/x\[i + n\] == y\[s + n\]/x[i + n] != y[s + n]/' \
    4f78d018ada117b43d39d1032eb82ed3a575139371eebb6879ea48954c577479 \
    62f9e2f8aa8c4bba1be34a038e63c467ec3f69a6e34fff2ba79c3c3a466769ba 2869
refuse wrong_guard 's/if k < o {/if k <= o {/' \
    0a7c85482414d99b3a0758daf9e4b88eda3b5c04af5d529056e91ec0105bf40a \
    a6483bacadbc6f72de17f33e59ab4a6ea64a0b3cf11b15b04cd3801645f43108 2869
refuse wrong_index 's/first_origin_intro(origins, data, fields, count, k + 1, o);/first_origin_intro(origins, data, fields, count, k + 2, o);/' \
    f92e5731f57657ce1c32144b6094bbc73ccffa0bb4b416ce705e119db79c3515 \
    68a8d3210c6a4ee4e29fc8fb3bfbbb5bbaf0992a405ccc924b7a01b9c1a6c771 2869
refuse wrong_literal 's/cors_origin_allowed(\[104, 44, 32, 107\], false, \[107\], 0, 1) == true;/cors_origin_allowed([104, 44, 32, 107], false, [108], 0, 1) == true;/' \
    456dc25393f98a18226ee711b7b9749da653b7f43b6f7a6d02079a5088edc5f2 \
    8305e382de54a0301f33e612f043d93a188c4ee8e54ec9209c1a14226407cc43 2869
refuse wrong_measure 's/decreases n - b$/decreases b - n/' \
    75ead92ad597663677134f4a75698350ce06dead09035418fc3e51874c04edcc \
    47bffcc770907a8b1f3cbba7c8e6c1496711f45d7bdd164133ad0bfbfaaa1699 2869
refuse wrong_negation 's/cors_origin_allowed(\[104, 107\], false, \[104\], 0, 1) != true;/cors_origin_allowed([104, 107], false, [104], 0, 1) != false;/' \
    12ed8d67da75703bc803b404fbc37a740ea3f48065dd408ad96b4398077ed9f4 \
    0d7d2d41b97751e5c1cc19dfc366c3b1c8538843567b9cf7335e7717e3b075d2 2869
refuse wrong_step 's/clear_before(list, a - 1)$/clear_before(list, a + 1)/' \
    6988febae6a85afd6fb69555c65f3bc6412c8a82acc140e6847bbc35ebf4e3e2 \
    f3a8de7902135e44c92a93038ca09eae98b4373f5f2d7c6f74ee7bf3dff27db4 2869
refuse wrong_subscript 's/clear_before_step(list@, (a + 1) as int);/clear_before_step(list@, (a + 2) as int);/' \
    79b31488c1607a27e99a1652a30af7f097eb260d6627abd611ceb2eb884ab803 \
    b2cb10049ef050e5d5caf48612f140a648d30849d281ea8055c3d728ee4ef0f4 2869
echo 'HTTP/1 full source proofs and mutation controls passed.'
