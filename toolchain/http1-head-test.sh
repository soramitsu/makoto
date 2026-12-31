#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope ends at h1_head after h1_bytes. The other eight modules are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-head.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-head.qualification"
sed 's/^through h1_head/through h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"
sed 's/^count .*/count 46/' "$pin" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "imported statements missing"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/6\nthrough h1_head\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse stride 's/invariant n <= cap \&\& 4 \* n <= fields.len()/invariant n <= cap \&\& 5 * n <= fields.len()/' \
    3f2c838922f0d984c43e84429aa745be978bccaffdd7091aedc5ee5772e06c8c \
    7eebb2aff66ed5efd8373f5ff4555f61e87213a4fd64ba76bab1620f6432e538 208
refuse short_splice 's/fields\[at\.\.at + 4\]/fields[at..at + 3]/' \
    c2314fccd7aa4e3625aba0a496d6da513886d166c56eadf6d9e0b07c4b5e600c \
    b249ee639d565eaea87db0f5c5f604e02301cccd12e89781882d393995e167a9 208
refuse bad_update 's/            count\[0\] = n;/            count[0] = n + 1;/' \
    66e23c21250e4d4149766ad2ab5effb7fe39643b4cd0ce577d01cadae8ed6ba2 \
    14980dbfbc41b303b61553ceb6c8f1d5f233aca685486c80ecc0347103bed40b 209
refuse wrong_line 's/invariant p - start <= limit/invariant p - start < limit/' \
    16a2bed23d9c8d110e96908faee8dc6c61c91dd962e083568cbceef8ae1bcce1 \
    6d0136ddc9cf2e9da74f2f2134c6ed4e91111c82e37fb102c8efc8d1d8abfa27 208
refuse wrong_call 's/ensures result == is_ows(b)/ensures result != is_ows(b)/' \
    f68e41b15c77c4fc547761b13d4b7e52bc70dbae5e9604adb2a00327194523a8 \
    ea64769a2327b506a41a5bb29fd0adf6fc6693991c4ccdda57164bb67c340812 208
refuse wrong_table 's/    FIELD_BYTE\[b as usize\] == 1/    FIELD_BYTE[b as usize] == 0/' \
    442e439b16716528baf131b71b12e41847df78f029fa1843a639044252ed1270 \
    a45d6d67b339dc1c2affe3fd57eb8046b22f6b251c3fa867ff4ba88063357c3b 208
refuse wrong_end 's/line_end(\[65, 10\], 0, 2, 8) == E_BARE_LF/line_end([65, 10], 0, 2, 8) == E_METHOD/' \
    32f371ea158f93d0dc0ca52aba4d14b0433fec5bdbe7d1feda427dc5e0b2c546 \
    a88dcfb30950dca913f2d7c335c9d7252c49303a74923f3ce120fdca0c5a6310 208

# These changes would resolve to the same unqualified names if use
# declarations, source modules or visibility were ignored.
refuse missing '/^use h1_bytes::is_ows;$/d' \
    7515bb4a4704253c00a57e233df874a36b68467224820b52298117c16eb3ef04 \
    9714a93fcc4e582261a86e28fa320bf31995ec10c28776e78f4b23a013720d0b 208
refuse private 's/^pub spec fn is_tchar(/spec fn is_tchar(/' \
    75d95883a037a53ab3ea7faa0efece800e4c085ca5fea3feeb74c24cb8f8dfaf \
    9714a93fcc4e582261a86e28fa320bf31995ec10c28776e78f4b23a013720d0b 208
refuse wrong 's/^use h1_bytes::FIELD_BYTE;/use h1_others::FIELD_BYTE;/' \
    61cb862fe4eb6eb986a0f0725d850c37a003ff93eb9a8c2cd405f5813c6ac861 \
    9714a93fcc4e582261a86e28fa320bf31995ec10c28776e78f4b23a013720d0b 208
refuse duplicate 's/^use h1_bytes::is_field_byte;/use h1_bytes::is_field_byte; use h1_bytes::is_field_byte;/' \
    a50d8c6909bc59869cdf55b7564056c1378f02496f6a5971176a421b76c58230 \
    9714a93fcc4e582261a86e28fa320bf31995ec10c28776e78f4b23a013720d0b 208
echo 'HTTP/1 h1_bytes and h1_head source proof controls passed.'
