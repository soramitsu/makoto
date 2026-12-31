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

printf 'makoto-seed/1 sha256:8137a7ba7e1249c59b2654a8af54dc68aafc875ee96f7364d0ad0fde5ca6bab4\n' > "$tmp/lock"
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
input 4877e7d50299b54c7d7caf86cb76d4cd978028916aece25a2478f67e443edbbb
statements 632337160c88d102d4d1ba86f867e4c9cc7fb358ab0a0205078a50b74d8e1cd8
count 639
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
    27ee453cb8aed3625c8e9c34608b421beddda0bb32546f417c5db70cff8a560e \
    e848961a19f64801ae609883fb2678fe2fcdd7393d3a52865694ddf96860bcef 638
refuse wrong_radix 's/v = v \* 10 + d;/v = v * 9 + d;/' \
    c67e04f10f05508330e13d1e1be5f01fa93c71c1e1283ed42c0e1b2d502daa40 \
    5817f21cc7d911547dc76b95e5ea26ea6c6296b1b3cfe19848401a97d5c39c67 638
refuse headroom 's/if v > (18446744073709551615 - d) \/ 10/if v > (18446744073709551615 - d) \/ 9/' \
    9016a0438ed5fe097ab96b9164de1227b877b2cf2cb229f5e9122da44c95a944 \
    d7cdcbe4401deab9b1cc3b71d3355616465e0acc0f2596c8cfb9f2eb8879e09b 638
refuse wrong_value 's/    out\[0\] = v;/    out[0] = 0;/' \
    249c0054cdc465eb3fe0797b874eec4ed4f91182619885b5a18b49678039384d \
    e3033d29b3787d020910cd48f8130e6496116c41ba53ae5038e6e74cf58dcdad 638
refuse wrong_output 's/\[0\] => \[42\]) == 0;/[0] => [43]) == 0;/' \
    d8dd6919693228e1387e1976633fe9354f171a04d4842bacd98d5a437ffd83e9 \
    1b3a6c319c2de0b1095435129e3b8787b0cf915d363e7b5dec91cfe3b3fbabd4 638
refuse edited_def '/^#spec h1_bytes$/,/^#/ s/dec(data, lo, hi - 1) \* 10/dec(data, lo, hi - 1) * 11/' \
    3e10fcaf0ee0109ab8013cb4f1e3fd8819174ad51ad2bb81275402609734048c \
    bfd39951bffbec60a6846957643828383565f2efda98590e7c9e0dad65980592 638
refuse edited_step '/^#spec h1_bytes$/,/^#/ s/dec(data, lo, hi - 1) \* 10/dec(data, lo, hi - 2) * 10/' \
    ef83a515790d9e1c4ef4c6c1dd0625b6cad807f779f9304a2282507b5bc57cfb \
    f946c78f0a0152ba34c2f5f6e5d7116d25c30cf1572eeecafb24b756c260d5c4 638
refuse magnitude 's/0, 1, 200, false, 10/0, 1, 65536, false, 10/' \
    02272165f5c54b33595d0c274b1f870ba0ac7c65725e652df7b12e3a466540bd \
    da87bafb00577f2ad403ee2e80e6e8fae767ad2fcf9c212395bf6f37549d0161 638
refuse scope 's/^use h1_fields::fields_have_token;/use h1_framing::fields_have_token;/' \
    9bd0b2b3059b66b9c4066887c5a4e324e10afe9136ec0742bc865a0aefcf868f \
    da87bafb00577f2ad403ee2e80e6e8fae767ad2fcf9c212395bf6f37549d0161 638
echo 'HTTP/1 framing import closure and mutation controls passed.'
