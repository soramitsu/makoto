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

printf 'makoto-seed/1 sha256:c01b703f22c06e189b50c5be2699d2050fe3c2f10cadf2f614684246a3cae5be\n' > "$tmp/lock"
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
sed 's/^count 1711$/count 1710/' "$pin" > "$tmp/changed"
reject "$tmp/input" "$tmp/changed" "truncated inventory"
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/10
through h1_target
input 598d775af101356664bcf944621b5b26def2a713c1fa05cb1cb4cc187a986adc
statements 7119f62c3cef0479926999daa844fb468a8aeb651798bc68126d71fc1749d848
count 1712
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
    7b4e57ea0e8381334eb4990019dfff7b0c0d60c0f15cdc828e748192b3191428 \
    90838be53b3ff497f3b17385dbab760d89be2c7fa3424f1657f2a70eef42e858 1711
refuse wrong_byte 's/line_end(\[65, 13, 10\], 0, 3, 8) == 1;/line_end([0, 13, 10], 0, 3, 8) == 1;/' \
    16b4fa55149c7fb5106dff6a21824a37ab0ded373d5bb62d1145f203c273a96f \
    b3e7cb2ba8ac41b0d1c54a9587faa025146be9814cd6fdb101945d33742d0516 1711
refuse wrong_suffix 's/\[1, 2\]) != 2;/[1, 2]) != 1;/' \
    97009b91b380351668eae0aa7b7e220146364c48c14ff7d0653aaaeb17efdfd9 \
    95dce68de60b2ef5f218244a4b1dc8ecec6bea3901c0594e710a1b95705fb78c 1711
echo 'Eight-module HTTP/1 qualification and mutation controls passed.'
