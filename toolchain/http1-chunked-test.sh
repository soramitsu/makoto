#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_chunked and h1_bytes. The other eight modules are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-chunked.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-chunked.qualification"
sed 's/^imports h1_chunked/through h1_chunked/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_chunked/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's/    st\[5\] = 0;/    st[5] = 0; assert st.len() >= 6;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/8
imports h1_chunked
input 91bfbe7be87756383723af86d9e6270bceff1ff1ad866a775656745f5d8ce9e6
statements b24fd0656c7c87085de558cad7072017f13920ea9e6fd083f62da73226094d82
count 360
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/8\nimports h1_chunked\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse bad_write 's/    st\[1\] = 0;/    st[1] = 1;/' \
    629a52c82937086953e05e3e377ef162b4c2927116de76f394b2ee4664f4e404 \
    d43fab09b97eb5e3c2e5556530fa9e5a76b2fb88e92853c7b50a182817b64ae5 359
refuse bad_range 's/for j in 0\.\.n/for j in 0..size/' \
    e10852c0e776c81b5720acaaabf6bcfdfe73282b940d0e52e9772fa81912dfc9 \
    9d28115a9bc2baa202292fc71b995b1fa2ca5e3db00b3b6b9cdb4a167bdcec0e 359
refuse mismatch 's/size -= n;/size -= 0;/' \
    5586d0252c6efe714c115f3da8310532c3105eae9ea3fe6d343b5df5fc6171a6 \
    e0f0165f9805eab13b188bfade3cfa01d80b139ca679d33471ba87784b6380de 359
refuse stuck 's/            r += n;/            r += 0;/' \
    1e28ca3976410c01c9438a2c66a3a10b77033ba6b901a6e09d441c0771da9874 \
    b648b3d6e034bdb787b21802a536d4c27f02d0a6a3277bbef1d4ed8e78688a4f 359
refuse unchecked 's/if size < avail { size } else { avail }/if size < avail { avail } else { size }/' \
    26fbf905ca50c2bf8ad3594cf334d9788de32f64dee329b4510d9c3252d8ef0c \
    f696be7ad501cb31488f8b1d41c83a85472de7cdfd7fe246a7354ae805782e26 359
refuse overclaim 's/w + n <= r + n/w + n < r + n/' \
    12c0f733fd8a66b9afcc80f443cb20aac9e6edad74cf1078b163740865c2e186 \
    d34516fe55a2e4c3a8ca113c096ac4379f29a6b64989df169cad19589153f0dc 359
refuse malformed 's/for j in 0\.\.n/for j in 0...n/' \
    57fb8cbc6c76552fbcfc43c7e956d6081f73dbbd8e29792595cb0e6776500580 \
    87ded4c6cb73fca9ee7737b40211d020d9a8d4acc76bb718ef8447cb1048109a 359
refuse escaped 's/    st\[5\] = 0;/    st[5] = 0; continue;/' \
    f74076262d9cad60683ea2a05e2bc336669f599af50a94cdb16e296bfeada5e6 \
    87ded4c6cb73fca9ee7737b40211d020d9a8d4acc76bb718ef8447cb1048109a 359
echo 'HTTP/1 chunked import closure and mutation controls passed.'
