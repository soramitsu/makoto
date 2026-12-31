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

printf 'makoto-seed/1 sha256:8137a7ba7e1249c59b2654a8af54dc68aafc875ee96f7364d0ad0fde5ca6bab4\n' > "$tmp/lock"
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
input 55e6e4a729893df7f307e63febb0a5dd4d19c9a17d473f4c5728be25b67399fd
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
    db9b15b54a8f924a5887cbd4201f3edcb102a32c847f40e19e95f2ae06c62828 \
    d43fab09b97eb5e3c2e5556530fa9e5a76b2fb88e92853c7b50a182817b64ae5 359
refuse bad_range 's/for j in 0\.\.n/for j in 0..size/' \
    b2cec51af5b7aa5c0a43358665e785ed85eb08e9f06aab5b448168135abb92af \
    9d28115a9bc2baa202292fc71b995b1fa2ca5e3db00b3b6b9cdb4a167bdcec0e 359
refuse mismatch 's/size -= n;/size -= 0;/' \
    185e2b7db9744079bb91bc19c5e964d16f5608798d87c24329c340160a504eb7 \
    e0f0165f9805eab13b188bfade3cfa01d80b139ca679d33471ba87784b6380de 359
refuse stuck 's/            r += n;/            r += 0;/' \
    3d9549436ea7754300b0a2de61006ec0d0ff99f0fc519b9e6fd683e499f650aa \
    b648b3d6e034bdb787b21802a536d4c27f02d0a6a3277bbef1d4ed8e78688a4f 359
refuse unchecked 's/if size < avail { size } else { avail }/if size < avail { avail } else { size }/' \
    a7a24211644e7c4a673e7789af07b1fcd1c5cce83c1d0b04d2826e15c3d26ee6 \
    f696be7ad501cb31488f8b1d41c83a85472de7cdfd7fe246a7354ae805782e26 359
refuse overclaim 's/w + n <= r + n/w + n < r + n/' \
    70be20bf36adc4c590ce2e8c0ee99c775b69d934c8026cba99f4b359adb9a5ae \
    d34516fe55a2e4c3a8ca113c096ac4379f29a6b64989df169cad19589153f0dc 359
refuse malformed 's/for j in 0\.\.n/for j in 0...n/' \
    fcdd38e80970b431bd7d99c424267d1ca9761b529a05163c21557181c107760a \
    87ded4c6cb73fca9ee7737b40211d020d9a8d4acc76bb718ef8447cb1048109a 359
refuse escaped 's/    st\[5\] = 0;/    st[5] = 0; continue;/' \
    f0873fe261c67ce9e9ceea555b36692ae9ec46a5c1749fd4de3eed3045bdc8fd \
    87ded4c6cb73fca9ee7737b40211d020d9a8d4acc76bb718ef8447cb1048109a 359
echo 'HTTP/1 chunked import closure and mutation controls passed.'
