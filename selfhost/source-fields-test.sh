#!/bin/sh
# Check typed record projection and the pinned IP address source archive.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/fields.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fields.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/fields
wire=$work/proof
model=source-model-v12
issue=issue-model-selections-v12
check=source-model-selections-v12

refuse() {
    expected=$1
    shift
    status=0
    "$d" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

cp -R "$pins/fields" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 3 source-model-candidate-v11 "$root" "$work/lock"
printf '%s\n' 'open fields::next_byte#s7.overflow.1' 'open fields::next_byte#s8.postcondition.1' 'open fields::read#s5.postcondition.2' > "$work/baseline"
cmp "$work/baseline" "$work/err"
"$d" source-model-candidate-v12 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 11 established 4 .* record_scalars 2 .* record_goal 1 .*open 0$' "$work/report"
grep -Fxq '11 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 11
test "$(grep -c '"profile":"makoto-model-selection/12","method":[1-9][0-9]*}$' "$wire")" -eq 11
test "$(grep -c '"method":360}$' "$wire")" -eq 2
test "$(grep -c '"method":365}$' "$wire")" -eq 1
# Compare ordered identities against the eleven independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = 1716afd0cdaf6e1d625a73f9100e2f235e6336427ce7b2733d4404d56b85cd03
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '11 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v11 "$root" "$pin" "$wire"
sed '2s/"method":360}/"method":0360}/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

# next_byte(255) is 256. Bind every changed proposition to the false
# source edit and check the selected procedures again.
spec=src/fields.spec.mkt
other=$pins/fields_wrong.pin
sed 's/result <= 256/result <= 255/' "$pins/fields/$spec" > "$root/$spec"
"$driver" lock "$root" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
refuse 3 source-model-candidate-v12 "$root" "$work/changed.lock"
refuse 3 "$model" "$root" "$other" --build
grep -Fxq 'open fields::next_byte#s8.postcondition.1' "$work/err"
refuse 1 "$issue" "$root" "$other"
sed \
    -e 's/sha256:c2bb094955b82c029dbfc96ba06aca51f5968a319f00a656d66dbee68924c092/sha256:e35e4f2bcc5cb1306124162f4c0bba5167e220edfb0ae2b0681b288b9ed757b0/g' \
    -e '1s/sha256:d8cd51ac56fa8eb5c67f1c77a4abb4aa172f9ded9ccc33981f0ff91d79810571/sha256:78e3d40c1fc3c8e4db87edb52042058e8affcbc09ca7a350041e555d0b3859de/g' \
    -e '3s/sha256:04e19c65be48423449f7d45255dde20ff0e3179659ef3fc19d2c7d0097fb29ab/sha256:85581c15ca33e56914ebc4dfc65d831a3544a79c4f59ee146c9418bb945d7343/g' \
    -e '9s/sha256:48c96f20d8d8c2bf1cee7bcd474bc89708a48eb9ff0f7591810a0a21dab06359/sha256:9d557cb13e74c80fa6b92a583d7354c5a8bdbd3ab6b2d979fa50cf138d900a5d/g' \
    -e '11s/sha256:8a2f30733a270813e4dd7bdaf6e5df7e487e301dfe0e2691f0090f9d6e32a211/sha256:a1366fa309794494a3e6dc0aae4f7ce43039eb6c420306f8bfeef1ec402664b3/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'e35e4f2bcc5cb130612' "$work/rebound")" -eq 11
refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked

# The old IP address pin still binds both rendered archives. Verify each
# proposition and compare every goal with the independent S0 inventory.
module=$kit/libraries/ipaddr
"$driver" lock "$module" > "$work/ipaddr.lock"
cmp "$kit/locks/ipaddr" "$work/ipaddr.lock"
sed 's@model/9 archive-coverage-v178@model/12 archive-coverage-v186@' "$pins/ipaddr.pin" > "$work/ipaddr.pin"
"$d" "$model" "$module" "$work/ipaddr.pin" > "$work/ipaddr.report"
grep -Fxq '673 source model obligations verified, including 0 checked weakenings.' "$work/ipaddr.report"
grep -q '^total 673 .* record_scalars 28 record_calls 10 record_nested 1 record_unfolding 4 record_congruence 1 record_goal 0 record_expansion_1 7 record_expansion_3 1 record_expansion_4 1 record_closed 2 record_alternatives 1 .*open 0$' "$work/ipaddr.report"
"$d" "$issue" "$module" "$work/ipaddr.pin" > "$wire"
test "$(wc -l < "$wire")" -eq 673
test "$(grep -c '"profile":"makoto-model-selection/12","method":[1-9][0-9]*}$' "$wire")" -eq 673
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = ebf58db16bf1311e28b51e7210ec05f206b9536cad84d50dccb58fa0a83c2f1d
awk -F '"' '$20 == "makoto-model-selection/12" && $23 ~ /^:3(6[0-9]|70)}$/ {print "open", $12}' "$wire" > "$work/solved"
cmp "$pins/ipaddr.open" "$work/solved"
"$d" "$check" "$module" "$work/ipaddr.pin" "$wire" --build-checked > "$work/verified.c"
"$driver" build-checked-locked "$module" "$work/ipaddr.lock" > "$work/locked.c"
cmp "$work/verified.c" "$work/locked.c"
"${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/ipaddr"
"$work/ipaddr"
echo 'Verified eleven record claims and all 673 IP address claims, including the 56 previously open obligations.'
