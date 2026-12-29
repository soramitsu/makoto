#!/bin/sh
# Variable shifts of narrowed inputs into unsigned 32-bit words.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/shifts.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-shifts.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/shifts
wire=$work/proof
model=source-model-v11
issue=issue-model-selections-v11
check=source-model-selections-v11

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

cp -R "$pins/shifts" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 3 source-model-candidate-v10 "$root" "$work/lock"
printf '%s\n' 'open shifts::fits_byte#s1.overflow.1' 'open shifts::fits_word#s1.overflow.1' > "$work/baseline"
cmp "$work/baseline" "$work/err"
"$d" source-model-candidate-v11 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 20 established 18 .* narrow_shifts 2 .*open 0$' "$work/report"
grep -Fxq '20 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 20
test "$(grep -c '"profile":"makoto-model-selection/11","method":[1-9][0-9]*}$' "$wire")" -eq 20
test "$(grep -c '"method":355}$' "$wire")" -eq 2
# Compare ordered identities against the twenty independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = ca36fc6232eed5bcde0a1036d33d5518eb35a06d977b7655a679fa8523e324b9
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '20 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v10 "$root" "$pin" "$wire"
sed '3s/"method":355}/"method":0355}/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

# 255 times 2^25 exceeds the target width. Rebind every affected
# statement without changing the selected procedures.
spec=src/shifts.spec.mkt
other=$pins/shifts_wrong.pin
sed 's/count <= 24/count <= 25/' "$pins/shifts/$spec" > "$root/$spec"
"$driver" lock "$root" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
refuse 3 source-model-candidate-v11 "$root" "$work/changed.lock"
refuse 3 "$model" "$root" "$other" --build
grep -Fxq 'open shifts::fits_byte#s1.overflow.1' "$work/err"
refuse 1 "$issue" "$root" "$other"
sed \
    -e 's/sha256:1147f3bb825b0fb56e55ead9627c761fad809b4bce6da59d36bba7c15f4c6208/sha256:2404a08818a60c78608cdc32547de4a1213fb38c60181e50bac074cc571033e5/g' \
    -e '1s/sha256:0836eb461dab189e0ab5d443d6a2ae4a9d89f6491873a8ddfc6de78e9d38ec05/sha256:9ee29a412f9367c498b6ac8c434de00066c160060d9f430b6f948b0e7a0b84a2/g' \
    -e '2s/sha256:dc77af6f338ec4831c2dc3543ee2ed0f9c778a3dca964d5c7bef2edf29dd5fc8/sha256:a6bc780cf39846f25b3cd1fc77a65ae55a779c5199c4d6373d12f181888343a9/g' \
    -e '3s/sha256:3cf37fbd886e79291ccf4497a8d44e3f1734cf4f48dd4dad7f42fa158bb27509/sha256:43fd4f95a6fb267c80ca2f890bda9900c3400de6e84ec033a15048f0a6e4ecfd/g' \
    -e '4s/sha256:974553f607cd01c4c64a63599f83379123db91e9cca192974a9b5f0fadba3c74/sha256:c773dc430525e2e56a5564bc34aa6b6605da74b0d3c953e4e2da96e127c953f8/g' \
    -e '10s/sha256:524f231d6d0a327012d3cfc8ce4107e5b03c23e8a3fc5ad62819b542fc4ad833/sha256:c4717d144e80fa052682e3bfd7b7788787fddcefd26c7c8eee23bc6521000669/g' \
    -e '13s/sha256:3274be919ab32f7b49968e918fc98ba6a7f45278eea09f44043f84babc9ffd12/sha256:784b5a6268dcb3d3cac4e291f67355067a4772b5ec6e57c29cc033c0f5f7d3e6/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '2404a08818a60c78608' "$work/rebound")" -eq 20
refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked

# The same profile proves both shifts in the linked kit. No closed-test
# assertion may be discharged solely from observations.
module=$kit/libraries/module_lattice
"$driver" lock "$module" > "$work/linked.lock"
cmp "$kit/locks/module_lattice" "$work/linked.lock"
sed 's@model/10 archive-coverage-v182@model/11 archive-coverage-v184@' "$pins/observed_lattice.pin" > "$work/frame"
refuse 3 "$model" "$module" "$work/frame" --build-checked
sed '1,2d' "$pins/module_lattice.open" > "$work/assertions"
test "$(wc -l < "$work/assertions")" -eq 5
cmp "$work/assertions" "$work/err"
echo 'Verified twenty shift claims, refused the false bound and retained five open tests.'
