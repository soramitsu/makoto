#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_framing, h1_fields and h1_bytes. The other seven modules are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-framing.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-framing.qualification"
sed 's/^imports h1_framing/through h1_framing/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_framing/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's/    out\[0\] = v;/    assert i == e; out[0] = v;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/9
imports h1_framing
input eaa4cf66ca2fb14898bfbf2a4416f246eecd7c605cf63237833c2029811f158f
statements 42da0fd3a2007658713548b1c0b62967e5fd08309ec1aaf143567d6a7933558b
count 664
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/9\nimports h1_framing\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse wrong_digit 's/let d: u64 = (b - 48)/let d: u64 = (b - 47)/' \
    0d5a9392f1cd566753e2961dfab38aac685541f19993a769e194dd40eed90d23 \
    1fb8826a52a0f79b1099ab50656dee33f3731b6260c547cf1e6931cb60ea7e79 663
refuse wrong_radix 's/v = v \* 10 + d;/v = v * 9 + d;/' \
    1e4b90d57e99a6697bf93f79d4e15d568f179058084659ed47291aa218844d47 \
    05b982c2496e488af7b5177447da2e5d2186ebbc57fb6edaf9cee0b03eca4d52 663
refuse headroom 's/if v > (18446744073709551615 - d) \/ 10/if v > (18446744073709551615 - d) \/ 9/' \
    71b19ec5ecc246fdc779acf1cd1f9c6de1047235cb533c2a2bfa2922fb904eeb \
    b59516e43bb689c744615da9743b4716b5e6dc723894754ecbc47403963fd0af 663
refuse wrong_value 's/    out\[0\] = v;/    out[0] = 0;/' \
    8ccad87265c550a83a254b0a296274ac1f515a2e082011915f518d8d84308004 \
    5c23dcbbd3e9934f60b07bfc2103497507ff12a305330d407de8200d60a696cb 663
refuse wrong_output 's/\[0\] => \[42\]) == 0;/[0] => [43]) == 0;/' \
    dd20548511fc7bfc97c6f90dd069812cc069da6cb3371f9cc3a3abc119a4cce5 \
    c48b1d58ec07f5d7d268fec0ff53531e3c901925edfc650b81b1a09a57cab0ee 663
refuse edited_def '/^#spec h1_bytes$/,/^#/ s/dec(data, lo, hi - 1) \* 10/dec(data, lo, hi - 1) * 11/' \
    41aa4d1dfd3cd40a58676b53d669c337c4946ab72314a56dd939dd865f6c1834 \
    eb060631b90e44a1da19c04dbf55ba7d32584e6356cbd4d6a166c7a9fc0929ab 663
refuse edited_step '/^#spec h1_bytes$/,/^#/ s/dec(data, lo, hi - 1) \* 10/dec(data, lo, hi - 2) * 10/' \
    bf9462a642c821802b88668a5e385fd5c773f85937e683a71c2005e5917595e2 \
    c2bf585ff17bcfcd569a6c9ccb6bbc47056ea072eb2b88fb40580bb1e9e51956 663
refuse magnitude 's/0, 1, 200, false, 10/0, 1, 65536, false, 10/' \
    93ec94ecf3fb9d01977c17f4d916661762b8b5b6eb641b01a1c9caac9eba49a6 \
    6a858b6a57613f994ab784b316412683cc86548d819e68ccf547037d54028539 663
refuse scope 's/^use h1_fields::fields_have_token;/use h1_framing::fields_have_token;/' \
    718a230fb4c72d25570614e1b651d46004a8a4e99bb2a07ba12299a72115d67b \
    6a858b6a57613f994ab784b316412683cc86548d819e68ccf547037d54028539 663
echo 'HTTP/1 framing import closure and mutation controls passed.'
