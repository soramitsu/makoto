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

printf 'makoto-seed/1 sha256:8137a7ba7e1249c59b2654a8af54dc68aafc875ee96f7364d0ad0fde5ca6bab4\n' > "$tmp/lock"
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
input a8765703e8d05ba694ffe00959f67ee16a5f6739181cee94f26d908e38cd3b53
statements 7c0bac3f433415c18eb8ecf3e810b5567c35ebc9e9de3107c29c8b34fc0973ee
count 2832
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
    cf35778b4360c6c190fb704f1a1e54927a83fe1d9c7d6985452fc72fd1f8ab46 \
    42f5831ef127e6acef55208eb6293e145d3bf9cacc2034f670289e669c04ec7b 2832
refuse wrong_bound 's/if a < m - 1 {/if a < m - 2 {/' \
    cdb3a792f8e5823324b1ed9fe59146b8aec7731784b2a5ec3638efe8b8971845 \
    bb61695352d0becea671af98e82338d4e544f1f829b76488f84977777ead5ad5 2832
refuse wrong_equality 's/x\[i + n\] == y\[s + n\]/x[i + n] != y[s + n]/' \
    0a553701bb00bd1839f08be43e3637d8421791ec1a62c5671345cb31743bd75c \
    c72323ca045c7fc94e5f476290c273e654c1aeed24f108e40806e96f670a8a36 2832
refuse wrong_guard 's/if k < o {/if k <= o {/' \
    b2cab1aeb3d144039b035f011af6e8e7c3263cdcba799b3871b0069167ed2fd6 \
    253e8a2c1ac2391a1bfa812e3deb36653f33ad481577ff974db70c7cc7cb4129 2832
refuse wrong_index 's/first_origin_intro(origins, data, fields, count, k + 1, o);/first_origin_intro(origins, data, fields, count, k + 2, o);/' \
    81a483aa18fb3198e8e52226399bb60b5a34208fa1976d140e65e717e57f2149 \
    eeff2178c1661ef34bc51a03542806b6bd067ba0d8abdb15d4d81f56ebcd2107 2832
refuse wrong_literal 's/cors_origin_allowed(\[104, 44, 32, 107\], false, \[107\], 0, 1) == true;/cors_origin_allowed([104, 44, 32, 107], false, [108], 0, 1) == true;/' \
    cf482bebca9199e813a552a94679ff554ab32b5477ed282836d41269d8e9e345 \
    abc7b66b4322013b4ea4dc7f14943b046bfc340c904cbd7ac2048adcd1884d65 2832
refuse wrong_measure 's/decreases n - b$/decreases b - n/' \
    4c5ff49906af095de538b21a82664da3dd2ffe8b67fee2fe2ae0d91772c185c8 \
    52c5aebd9bb623647d9ad161bb6f0457110743c04368bcf4329461ebd860eecc 2832
refuse wrong_negation 's/cors_origin_allowed(\[104, 107\], false, \[104\], 0, 1) != true;/cors_origin_allowed([104, 107], false, [104], 0, 1) != false;/' \
    3a650c75694aae9065c87cc8d2362d676deaa6ff864dfee0a35433972678323b \
    13b7e2cf451a47d3616d0ca90dd0871f4fbc5b078d51f57a810da05093995139 2832
refuse wrong_step 's/clear_before(list, a - 1)$/clear_before(list, a + 1)/' \
    5d66186ae37d4cd1a3ebb3431848d1f0efb9faa304329babaea8bd62fe80cdfb \
    2224fb185bbe55fec1ad10a6ff7334cf368661fd6c601c066e739184877fff5a 2832
refuse wrong_subscript 's/clear_before_step(list@, (a + 1) as int);/clear_before_step(list@, (a + 2) as int);/' \
    1cfea12ca21a8c3533fcf5b5b3688405a996153a54beef77ff2886f0bf8369a0 \
    326ff337c40c9764681fba7a987d57f4b02a3fae1f87dd16b6c4dfbc1e74e786 2832
echo 'HTTP/1 full source proofs and mutation controls passed.'
