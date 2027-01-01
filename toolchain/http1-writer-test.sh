#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_writer, h1_framing, h1_fields and h1_bytes.
# The other six modules are bound by the input digest.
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
"$derive" qualified "$tmp/input" "$here/http1-writer.qualification"
"$derive" qualified "$tmp/input" "$here/http1-nine.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-writer.qualification"
sed 's/^imports h1_writer/through h1_writer/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_writer/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed 's@/11$@/10@' "$pin" > "$tmp/older"
reject "$tmp/input" "$tmp/older" "older profile"
sed 's@/11$@/011@' "$pin" > "$tmp/older"
reject "$tmp/input" "$tmp/older" "leading zero"
sed 's/\[52, 50, 0\], 0, 42) == 2;/[52, 51, 0], 0, 43) == 2;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/11
imports h1_writer
input b8014253b0d233258ce1f5b1339618893ae485900430148c86830df32d853001
statements f09bfbbd9eabf3845df075f0698380c8924182090a8e32bb0d7e3339ec016e29
count 1324
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed example"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/11\nimports h1_writer\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse appended 's/vec_put(\[1\] => \[1, 2\], \[2\]) == true/vec_put([1] => [2, 1], [2]) == true/' \
    900feb1f2fa4a87d2b56f5a3c5bf2d4e482a4956cbb82d061c8186509959d924 \
    7f594f8885294b53eb057d74ddb5407dc83bc7a592180958b2b70b51e6f4b709 1324
refuse bound 's/assert width(18446744073709551615) == 20;/assert width(18446744073709551615) == 21;/' \
    cb5db7f9c243d687200dabe1cf8429030ef0edc15924e4375dd6347abf6499ce \
    ee74ba1cb40fab843710db19bf34a2a5a1ad2d67ba8f546519a731de7bdfedac 1324
refuse bounds 's/TARGET_BYTE\[target\[k\]/TARGET_BYTE[target[k + 1]/' \
    56bada497fb61195a1ca87330ab60eb6330d8a4839fe492d6ad99c359641adf0 \
    cbf8dcbc38aecba5207e45603a7cf1eb84a480190384760f381c51068de03f92 1326
refuse digit 's/d\[last\] = 48 + low;/d[last] = 47 + low;/' \
    d9067dee114589a7331c4234610d593467d9702151ffc36be5097fcd6332b718 \
    a82b1bcc851dd4b7625eb51ba6a758b16fe3e89df9630e0d5a887350d6e371f2 1324
refuse equation 's/if n < 10 { 1 } else { width(n \/ 10) + 1 }/if n < 10 { 2 } else { width(n \/ 10) + 1 }/' \
    8b2014ea1e39a0f5308c9c07a6cb413b7ce368ba55943051b759e5356f038214 \
    fe61f61a9f6e0b1b7170b05c7c11984a2daebbb899d7596de7f8129aa06b2d36 1324
refuse frame 's/out\[pos + k\] = bytes\[k\];/out[pos + k] = 0;/' \
    0eaa2841e65a57b4b3082894f4e4f6c73e20ff291bbc91add9685461c65f319b \
    7851c035c1ae2e83578fa82fbdc3de62ef37fdd8604fa70b28c9e3eeedef517b 1323
refuse literal 's/\[52, 50, 0\], 0, 42) == 2;/[52, 51, 0], 0, 42) == 2;/' \
    8d0c6ee999c6905f2f97f2fa006f570f033696cc0aa72b4a49dba3155e1a6c40 \
    dfd7a141609494dd2641bac54abf68ed1dbf5d2491c9dc8f1d6a93622090c12c 1324
refuse one 's/v = v \/ 16;/v = v \/ 1;/' \
    123046b13f84ff0d9796b0fe13a0ba7ab4cbe5d26e3825e15e3e9121ba5112ae \
    125128b917d803a555ea3035358fe594401a11a652468b7d2483be54d619920f 1324
refuse reserve 's/reserve(\&mut out, bytes.len())/reserve(\&mut out, 0)/' \
    228ed8f7e5b4ea88ebcfc75e8307547477dcfa041ae6dc27d445c864b91bc009 \
    b09be9d84ed472121e7c8e52399a722700a2b6d9dfb523d701af019b3ccf00e8 1324
refuse step 's/width_pos(n \/ 10);/width_pos(n \/ 1);/' \
    1766ff01869f1976123e14025ad135c52b6d92a416a1a4cdea7beaee9d6a56fc \
    3e3585e771fed8795d71ae34e01b2dca8005bce2fc39958c4a5f9fb63e37b3ab 1324
echo 'HTTP/1 writer import closure and mutation controls passed.'
