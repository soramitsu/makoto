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

printf 'makoto-seed/1 sha256:c01b703f22c06e189b50c5be2699d2050fe3c2f10cadf2f614684246a3cae5be\n' > "$tmp/lock"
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
    3bd56f6b6ce4de046edf1a382cfba6b831e05cd6f70fd2d7d0bd64514387ac8f \
    4cbcdc079365baf239fabf4b4f0990d78853d6d972f19caefd7bf6032fb046a1 216
refuse short_splice 's/fields\[at\.\.at + 4\]/fields[at..at + 3]/' \
    ead3ca47937e79fba2f29a4bf30ce4cb1a6d4587fa1bcf0a938965d7fce58aac \
    94d28fca40d35bf2b8c2955ffda1766c82a4a2b961de83ce186c3608d717b825 216
refuse bad_update 's/            count\[0\] = n;/            count[0] = n + 1;/' \
    6a4b4efdf9c60b6b760501e9184eb94f5cf028c069e5f51c5d2ab1f5d8c539b7 \
    760ee88279457dc9e5bbf9b03b0829633980e509a7a4ecd4e5737de92467937d 217
refuse wrong_line 's/invariant start <= p \&\& p <= stop \&\&/invariant start <= p \&\& p < stop \&\&/' \
    6c213b8ab9b936baba0feaed73985e414364423b9ee23e080ef5c0e8a356c2a3 \
    1cd1e6b8468d5bce40e69fee8ab37da9956c226390cf73936a38114b40ffaf64 216
refuse wrong_call 's/ensures result == is_ows(b)/ensures result == !is_ows(b)/' \
    41713922b79061ba7bda0b2603b66777e0c0ae9dde09ecf14ae84938257a76b6 \
    9fb6995a945cfbaccde4fe6013d556e9bc76630baf7208d994137451a6cd719f 216
refuse wrong_table 's/    FIELD_BYTE\[b as usize\] == 1/    FIELD_BYTE[b as usize] == 0/' \
    39e4f5dde602e616cf4a1d2bc38593f68bd77c7e183f9ab533ed2744e85d0cf0 \
    3883ab6d4610c4abcd83594fa69aaa81d10a35737a958a40b0c129d1aaf63cec 216
refuse wrong_end 's/line_end(\[65, 10\], 0, 2, 8) == E_BARE_LF/line_end([65, 10], 0, 2, 8) == E_METHOD/' \
    6f1cb17d6019102bd2a37e5e5aaf4d24cfa4d38540e09f47b20979577bad3787 \
    49e2d28a038cf6dd3e13172971e5925304fc9e009475d5167991da5c97c06081 216

# These changes would resolve to the same unqualified names if use
# declarations, source modules or visibility were ignored.
refuse missing '/^use h1_bytes::is_ows;$/d' \
    b07f57c97c10055b596e84a10debca17504055d36b78f38eaf005e0f085360fc \
    a2f377f4e9c4e5dc38df88e3cade753b979ca6be4de64719d9b804886b2e6ccf 216
refuse private 's/^pub spec fn is_tchar(/spec fn is_tchar(/' \
    6eab2e0385a14c3caa3e58a168ab307046da43da0f153eb3edfcd0dd8c65b5cb \
    a2f377f4e9c4e5dc38df88e3cade753b979ca6be4de64719d9b804886b2e6ccf 216
refuse wrong 's/^use h1_bytes::FIELD_BYTE;/use h1_others::FIELD_BYTE;/' \
    e8bde611468aae481ce9cbbc1a2650317682684f873b0a96ae3599df0e0b662a \
    a2f377f4e9c4e5dc38df88e3cade753b979ca6be4de64719d9b804886b2e6ccf 216
refuse duplicate 's/^use h1_bytes::is_field_byte;/use h1_bytes::is_field_byte; use h1_bytes::is_field_byte;/' \
    bd42e7379e6653901d7bab16267a38a5a26af1255e55b876f595fe9b161475ec \
    a2f377f4e9c4e5dc38df88e3cade753b979ca6be4de64719d9b804886b2e6ccf 216
echo 'HTTP/1 h1_bytes and h1_head source proof controls passed.'
