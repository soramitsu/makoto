#!/bin/sh
# Check the unchanged language_tags library under its frozen source lock. The pin
# commits to all 399 generated library statements, including the goal order.
set -eu
derive=$1
package=$2
library=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-language_tags-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
printf 'makoto-seed/1 sha256:93cede17e59a2232a27863e75897f2a126cfc174477e1fad2ebb1f805b9f43b1\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/language_tags.qualification"

# Each pin below is the independently exported input and statement pair
# for one changed package, so refusal must survive a complete rebind.
refuse() {
    sed "$1" "$tmp/input" > "$tmp/changed"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount %s\n' "$2" "$3" "$4" > "$tmp/rebound"
    for pin in "$here/language_tags.qualification" "$tmp/rebound"; do
        status=0
        "$derive" qualified "$tmp/changed" "$pin" > "$tmp/out" 2> "$tmp/log" || status=$?
        if [ "$status" != 1 ] || [ -s "$tmp/out" ]; then
            echo "Unexpected acceptance or error for $1" >&2
            exit 1
        fi
    done
}

refuse 's/b != 9 && (b < 32 || b > 126)/b != 9 \&\& (b < 32 || b > 127)/' \
    fdc45ba19dd7f938ad9450f8d7667426a7ddcca57e5c6ee1277d27a91409c09a \
    0ffdb7a5410f113aa3f9515dfa7362ca954db3ee9b288ff4ec61ba8b28cd91cd 399
refuse 's/return Span { s: a, e: b };/return Span { s: b, e: a };/' \
    434b164770d73a9c6a7b5d4e9388c50f3c83ae20d9fb6d315ea1c25fe41cff9f \
    1f54ecb1ea9dd12666c90fd6b30cce40751e38b110bd73cadd86c2d4d202c664 399
refuse 's/example parse_tag(\[101, 110, 45, 85, 83\]) == Tag/example parse_tag([101, 110, 95, 85, 83]) == Tag/' \
    17f4734960183475a692fe318444ecc9b75663e81166a5f9f4851fc1402eb2e1 \
    555a1ac03f1020ec896a9f36da0e03f549959cd346d7224b1657337bf2af10a4 399
refuse 's/result.ok ==> result.start == 0/result.ok ==> result.start == 1/' \
    f08141ef8a7e31d24a81224a9e4dbbb4817ee354bf3744f3e768de683a4dd915 \
    7626a4ed1937a7356fe5674bd6e78dd06e8f3ca0ca35fcbcf0fa3b211688a6fb 399
refuse 's/same_ci(&t, s, &GRANDFATHERED, gs, e - s)/same_ci(\&t, s, \&GRANDFATHERED, gs, e)/' \
    7db03a0e28a30d6f6938be3eed93119c137bfc53fa24c7bffadccaf20193b304 \
    937aa28f4e457b314e83724bcb73fadcd5bc3ac59257c5447ed2594184abf138 398
refuse 's/invariant a <= b && b <= t.len()/invariant a < b \&\& b <= t.len()/' \
    a52ce51f9814ccd8595581660d8efeda731fd733d418f722a7a5ab6bf295ca0c \
    487716dbcb63d8570cf573a211a2503536141fccd4ffd5442b976cf95e453308 399
echo 'Language tag statements and twelve mutation refusals passed.'
