#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope ends at h1_request after h1_bytes and h1_head. The other seven modules are input-bound only.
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
"$derive" qualified "$tmp/input" "$here/http1-request.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-request.qualification"
sed 's/^through h1_request/through h1_head/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"
sed 's/^count .*/count 216/' "$pin" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "request statements missing"
sed 's|statements/7|statements/6|' "$pin" > "$tmp/v6"
reject "$tmp/input" "$tmp/v6" "prior profile"
sed 's/    let l: i64 = request_line/    assert p <= c; let l: i64 = request_line/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/7
through h1_request
input 61ec9532cacc7b68366220903c0666a857276aa0f345721e7a4487ef15efa17e
statements 3e1640a4317582b800c580946ec8046c1d8d597208db629ef58cabd5f1d367c7
count 373
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/7\nthrough h1_request\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse no_advance 's/            found = true;/            found = false;/' \
    07bcd3cfd9dd10cc04d102356ec3770d9d6a53fdffaa418d9294de7bb91d77ec \
    e5eb1f4a73e16436a2821408cb6cdb57551c99f10b16995ecc36c864c8cfa5d0 372
refuse reversed 's/end - p + (if found { 0 } else { 1 })/end - p + (if found { 1 } else { 0 })/' \
    32837c4e169bccd7e6e792a0bc4a279b6fb554b8fe0a239601918c339fa6cd67 \
    1fcd48821897a8c1a37fb43b18d98a5f1b5fec32fff9adf606e9a489ba741215 372
refuse write_location '/^#file h1_request$/,/^#file h1_fields$/s/head\[5\.\.6\]/head[4..5]/' \
    c37900102374d1eb8a5e73721c327aa365a196428596554420d1c1e7d06332ab \
    18c1cae992ecfeca8a6472beaed47a31d2ba3fc3253515fd2e9021e861a34094 372
refuse overrun '/^#file h1_request$/,/^#file h1_fields$/s/head\[5\.\.6\]/head[5..7]/' \
    e490bac0fe1d4b4dd9fc260a66b14bd5921c0c7f22dc54db3192373e4a8067ed \
    116e1716d042639be1a7d78d6d484220e0436ac2dd83fb67fa7cf7b3f38ad5f5 372
refuse suffix 's/ensures result > 0 ==> head\[4\] <= 1/ensures result > 0 ==> head[4] < 1/' \
    21923fb6cbd6b86490876e7aeef2e6ae355f717853e6b038bd7973313a7f60d0 \
    368d8a329ac67fbbb11f189108e91333066bbbc1fc9232f81b3d945691924d77 372
refuse distance 's/head\[3\] + 10 < result/head[3] + 14 < result/' \
    734536ffd6b1bcbb7720c8947be2aaeecfc75d96563826eb4f7d47adfa34cd9f \
    ca860b2558f4f663165c6804c1c9fde73edb92d90e34255f5899a19060eeb478 372

# The public callee must be imported from its declaring module.
refuse missing '/^use h1_head::line_end;$/d' \
    03f487e3740a7a2c6123746f6a2d736653f4432d2c3dec0c8b922f6db223bd90 \
    492a946339f596e69024cad650e630ab68dd7000a12cb571fd12a8cef1378d4f 372
refuse private 's/^pub fn parse_fields(/fn parse_fields(/' \
    28967b4de32d153dd3aecbbb2e0f04254721889fab37023d6f8a1dfdb877b6ef \
    492a946339f596e69024cad650e630ab68dd7000a12cb571fd12a8cef1378d4f 372
refuse wrong 's/^use h1_head::parse_fields;/use h1_bytes::parse_fields;/' \
    2c5eeab900f75c3656778b9d238fbb5d833bfe2fa71885038aa3104659f29f67 \
    492a946339f596e69024cad650e630ab68dd7000a12cb571fd12a8cef1378d4f 372
echo 'HTTP/1 source proofs through h1_request and mutation controls passed.'
