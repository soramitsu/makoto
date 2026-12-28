#!/bin/sh
# The original A32 reader supplied the independent digests for these
# synthetic instruction streams and all eight NZCV leaves.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/a32_reader
else
    bin=$1
fi
reject() {
    if "$bin" "$1" "$tmp/input" >"$tmp/invalid" 2>"$tmp/error"; then
        echo "Unexpected acceptance of $1 input" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s "$tmp/invalid"
    grep -q 'invalid A32' "$tmp/error"
}
printf '%s' '(za ^ zb) (x ^ y) (z0 ^ z__) (za^zb)' > "$tmp/input"
test "$("$bin" prepare "$tmp/input")" = 'wireXor(za,zb) (x ^ y) wireXor(z0,z__) (za^zb)'
printf '%s' '/* wireXor */' > "$tmp/input"
reject prepare

test "$(jq length "$here/traces.json")" = 16
i=0
while [ "$i" -lt 16 ]; do
    jq -c ".[$i]" "$here/traces.json" >"$tmp/input"
    "$bin" project "$tmp/input" >>"$tmp/observed"
    i=$((i+1))
done
test "$(shasum -a 256 "$tmp/observed" | cut -d' ' -f1)" = 2f7e53f1749aaba0ac2c50c94a4d0a1d7ccdd1cdce88a22f95566fa56570e71a
for change in \
    '.[0] | .[1].finite.n += [16]' \
    '.[0] | .[1].finite.d[0] = 1' \
    '.[0] | .[1].parameters |= reverse' \
    '.[0] | .[2][2][1] = "PSTATE.V"' \
    '.[0] | .[3][2][3][1] = "zPSTATE.zV"' \
    '.[0] | .[3][2][3][2][1][1] = "5"' \
    '.[0] | .[3][2][3][2][2][2][2][0][1] = "64"' \
    '.[0] | .[3][2][4] = ["jump",0]' \
    '.[0] | .[2] += [.[2][0]]' \
    '.[0] | .[3][2] |= .[:-1]' \
    '.[1] | .[1].finite.d = [range(16)]' \
    '.[2] | .[3][2][1][1][1] = "zALUWritePC"' \
    '.[2] | .[3][2][2][1] = ["var","zd"]' \
    '.[7] | walk(if .=="zShift_C" then "zShift" else . end)' \
    '.[8] | walk(if .=="zAddWithCarry" then "zShift_C" else . end)' \
    '.[11] | walk(if .=="sail_signed" then "sail_unsigned" else . end)' \
    '.[13] | walk(if .=="32" then "64" else . end)'
do
    jq -c "$change" "$here/traces.json" >"$tmp/input"
    reject project
done
"$bin" arithmetic "$here/adder.json" >"$tmp/adder"
test "$(shasum -a 256 "$tmp/adder" | cut -d' ' -f1)" = ac94e029b431bee5899dc2acbc2eb3620ead4b73456241bd63ff8869f2b270ff
for change in \
    '.[0] = "true"' \
    '.[1] |= sub("0b1";"0b0")' \
    '.[3][4][2][2] = ["lit","0b0"]' \
    '.[3][6][2][3] = ["lit","0b0"]' \
    'walk(if .=="sail_signed" then "sail_unsigned" else . end)' \
    'walk(if .=="eq_bits" then "eq_int" else . end)' \
    'walk(if .=="ztup0" then "ztup1" elif .=="zout.ztup0" then "zout.ztup1" else . end)'
do
    jq -c "$change" "$here/adder.json" >"$tmp/input"
    reject arithmetic
done
echo 'Matched 16 A32 traces and eight addition leaves. Refused 25 controls.'
