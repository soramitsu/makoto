#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_fields and h1_bytes. The other eight modules are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-fields.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-fields.qualification"
sed 's/^imports h1_fields/through h1_fields/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_fields/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's/let mut k: usize = s + 7;/assert s <= e; let mut k: usize = s + 7;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/9
imports h1_fields
input 35a99a3e58cc3b4a07033cfe850aa1510fd0cad6555b65215de8045ffb767097
statements 5c793fa7f16e15b5d6f5ec3a3ede6012f3ea7e36f72ed982f5668cef541a346b
count 464
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/9\nimports h1_fields\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse prefix 's/data\[s + 6\] == 32)/data[s + 6] == 33)/' \
    ada87148441f15f0c4b9fc087e467a00bbd4bb7626b2a540742ca54e57718a2a \
    b2887b6cd357695ed3e49b5085e7a91407678ced9b5b0090e3784f841f82e0f3 463
refuse upper 's/33 <= data\[k\] \&\& data\[k\] <= 126/33 <= data[k] \&\& data[k] <= 125/' \
    f1ea314f8fe7d2a7f19f5702da7b3b4135ebf9a500c2b0477d6194464ea6a3d7 \
    b044581ab388ad720c9cb53ce8043cb706f4fcd8cb6ea59597844737182e88c8 463
refuse lower 's/        if data\[k\] < 33/        if data[k] < 32/' \
    12e7b3de42651ad9cc4fb74c9628310586f0acbba20f99c10306694e50ed55b5 \
    2a2a80ca247d342d7d07c0388b120671c021f4af894ac5b5de3466d87edac3f3 463
refuse scaled '/^#file h1_fields$/,/^#/ s/invariant at == 4 \* k \&\& at <= fields.len()/invariant at == k \&\& at <= fields.len()/' \
    8a87cd0162bf39f7d080783befd1857efa6671f5652adda8208527a3ccfb53ef \
    9596df41ebb7ea72abf796288d5c21f08fe5fe6293c54222c16308838b8e94c9 463
refuse wrong_start 's/114, 32, 120\], 0, 8) == 7;/114, 32, 120], 0, 8) == 8;/' \
    77ebf0de3db46e10e36f4df903d6e7351385ec1340fd1cb45af2b218568db0ef \
    6acdf133488fc7af7d6de5fb038cf3b2629f6bd24051e015eb3c57034a6bece9 463
refuse bad_byte 's/114, 32, 120\], 0, 8) == 7;/114, 32, 127], 0, 8) == 7;/' \
    378f379fce0e9dcf543091845c796c80e0c2d48a17c024022bea63621960db85 \
    7f4cf7326265cd36a18c1d73156f2b71c7115d7f25c6b7f992158f3232611e6c 463
refuse cycle 's/visible_run(data, s + 7, e)/exact_bearer(data, s + 7, e)/' \
    6fb81c2f7bb2b46eeb8f4ce775d38b2625146b6cfb4b3e2d83feef6d69a53d1c \
    02d635653c9967aea9ebfa079576335402e3a34c9872ecfed27dc464e8f0bcd0 463
refuse missing 's/^pub spec fn visible_run(/pub spec fn missing_run(/' \
    f2ee5db3e067ddb61d3942ada9133dde99351777c81992c9d096683e70be0fe4 \
    02d635653c9967aea9ebfa079576335402e3a34c9872ecfed27dc464e8f0bcd0 463
echo 'HTTP/1 fields import closure and mutation controls passed.'
