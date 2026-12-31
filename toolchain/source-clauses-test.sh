#!/bin/sh
# Multi-clause lemma calls, unsigned maxima, assigned shifts and guarded returns.
set -eu
export LC_ALL=C
d=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/clauses.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-clauses.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/clauses
wire=$work/proof
model=source-model-v9
issue=issue-model-selections-v9
check=source-model-selections-v9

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

cp -R "$pins/clauses" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 1 source-model-candidate-v8 "$root" "$work/lock"
"$d" source-model-candidate-v9 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 10 established 10 .* open 0$' "$work/report"
grep -Fxq '10 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 10
test "$(grep -c '"profile":"makoto-model-selection/9","method":[1-9][0-9]*}$' "$wire")" -eq 10
# Compare ordered identities against the ten independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = f9accb6ec40b68e1c8d238dea4c05b5248badee9cc32bbcbefe648492454fab1
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '10 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v8 "$root" "$pin" "$wire"
sed '4s/"method":/"method":0/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

# The surviving branch returns 65535 >> 8. Changing the advertised bound
# to 254 leaves its postcondition false despite fresh source and proof IDs.
spec=src/clauses.spec.mkt
other=$pins/clauses_wrong.pin
sed 's/result <= 255/result <= 254/' "$pins/clauses/$spec" > "$root/$spec"
"$driver" lock "$root" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
refuse 3 source-model-candidate-v9 "$root" "$work/changed.lock"
refuse 3 "$model" "$root" "$other" --build
grep -Fxq 'open clauses::high_byte#s8.postcondition.1' "$work/err"
refuse 1 "$issue" "$root" "$other"
sed \
    -e 's/sha256:1cf487fb70d1ac3bae32b3cd76cbfbf7bca7bc4bdf469c9e1fcd13308cce66c1/sha256:0c8b730b9f715689008d56d782da774dec6ed334c5e78a9f989581f1f1b924b9/g' \
    -e '5s/sha256:b6313892ea0a10942c5ea4c1703812e812a68dbf1a12bca7644f44ecba3b1c51/sha256:17739b21fa432714e4819fa057995111a0997bea23973da6f5c36fc5167e5df1/g' \
    -e '6s/sha256:284f28040920cb5debcd4924fb789d791348f90798d01fe0a29fa52a193ed0a9/sha256:138c648299544bef17e8531b2d32ba81271644daaf667c850eaff5c857e7f302/g' \
    -e '8s/sha256:d0f84a318bf9483dcb4364260d08436b10e18999f7d9557de31d9e7d57d053d1/sha256:80d2cdfb9fcab6e67ba71dbfd796abd220d44db5ebb804130f0594bc41711b7a/g' \
    -e '10s/sha256:61a38384d417f8ad58baa6f4ed60cd42425e1176edcab5a2a242f544f31f4304/sha256:8f2e463b887a9c1f52c79d2bb05c20508d8dfaa6b51da548724900303c7aa5e8/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '0c8b730b9f715689008' "$work/rebound")" -eq 10
refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
echo 'Verified all ten clause claims and rejected the false rebound postcondition.'
