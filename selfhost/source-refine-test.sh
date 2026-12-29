#!/bin/sh
# Conditional lookups, option cases, instantiated contracts and loop exits.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/refine.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-refine.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/refine
wire=$work/proof
model=source-model-v17
issue=issue-model-selections-v17
check=source-model-selections-v17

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

cp -R "$pins/refine" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 3 source-model-candidate-v16 "$root" "$work/lock"
grep -Fxq 'open refine::absent#d.lemma.1' "$work/err"
"$d" source-model-candidate-v17 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 33 established 6 .* excluded_payloads 1 presence_tests 1 conditional_pairs 1 zero_instances 1 endpoint_contracts 1 .*open 0$' "$work/report"
grep -Fxq '33 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 33
test "$(grep -c '"profile":"makoto-model-selection/17","method":[1-9][0-9]*}$' "$wire")" -eq 33
for method in 570 571 572 573 574; do
    test "$(grep -c '"method":'"$method"'}$' "$wire")" -eq 1
done
# Compare ordered identities against the thirty-three independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = a2ea353e8b549a89d3e0d72bc6ab7f915fda7cbe398f29cb8bc9a52a67371cea
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '33 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v16 "$root" "$pin" "$wire"
sed '8s/"method":/"method":0/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

sed 's/"method":574}/"method":573}/' "$wire" > "$work/wrong"
refuse 1 "$check" "$root" "$pin" "$work/wrong" --build-checked

# Change one premise or assertion at a time. Each fresh pin binds
# the resulting source and claims, including the false proposition.
check_false() {
    cp "$pins/refine/src/refine.mkt" "$root/src/refine.mkt"
    cp "$pins/refine/src/refine.proof.mkt" "$root/src/refine.proof.mkt"
    f=src/refine.proof.mkt
    if [ "$1" = digit ]; then f=src/refine.mkt; fi
    other=$pins/refine_$1.pin
    sed "$2" "$pins/refine/$f" > "$root/$f"
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    refuse 3 source-model-candidate-v17 "$root" "$work/changed.lock"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open refine::$3" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    test "$(grep -c "$4" "$work/rebound")" -eq 33
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

sed \
    -e 's/sha256:52737be49308cf7e9403c37d7fcd00b35c11da8ff5bea070001ebe1504f63343/sha256:668d1d4e7d117c21e6595580455f36f654f3479324edd75cdd08af29f15d3194/g' \
    -e '8s/sha256:010be073a78bad59e6ee4ea0f3385d71e2e61a144e8c3bc51c54dd6ef25fb068/sha256:9e6f53727539ab8eb2e9daa5fc057b6cc9602723295f06febed887c0957edde1/g' \
    "$wire" > "$work/rebound"
check_false wrong 's/expected == limit/expected < limit/' 'absent#d.lemma.1' '668d1d4e7d117c21e65'

sed \
    -e 's/sha256:52737be49308cf7e9403c37d7fcd00b35c11da8ff5bea070001ebe1504f63343/sha256:ae058a8aff77a8d1b81cbb0c4871b5f399b72b18fac0a936e645714910dadea0/g' \
    -e '29s/sha256:6a0b9b1e2c303630c160cc3d9205eac75b85c3a8c5495cc4bdb3b7628e361cbf/sha256:2e9fa8e4a87b281d4a9021157d004bdf4fb8cca72299b727878581c90db3b8bd/g' \
    "$wire" > "$work/rebound"
check_false digit 's/0 <= x && x < 16/0 <= x \&\& x < 15/' 'present#s2.assert.1' 'ae058a8aff77a8d1b81'

sed \
    -e 's/sha256:52737be49308cf7e9403c37d7fcd00b35c11da8ff5bea070001ebe1504f63343/sha256:61182a4437741fc92d38da8a4c5c5850dd5cc0f0cb03592f76be40199bd3ed57/g' \
    -e '18s/sha256:d17d62a0eba88e24599c888be71285618f19eb2af10b46ce9f15b26e584adf09/sha256:ac2b01579a99b1babf1df9b88840537ad0fb46cc488fd28925a4dfef40cd1185/g' \
    -e '19s/sha256:a25dc05a7bd2010f890c8198ddd581a82bde13f1db694950c4991e48b5fd7b44/sha256:eeddc658cda5bfd34f15c281b2e1b4d42dbf02f4aaf321db2a079b758b7d99fd/g' \
    -e '20s/sha256:1e6828be6d07b7a49661e7febd1c9e198947b558a211f41b6771f3ad75f8a139/sha256:415061f3f7fb1248f50c7d1a4ef70217d467cb47607a40dd3aeb6b5eb86556d8/g' \
    -e '21s/sha256:2b273ec062325521ac8011c419a45b8e4023ab1de51be68254286ca7795a2b1e/sha256:92ede1e36e3979d934337c2c0346e026df4fc54c2c8cb116e9fec24db71eb90b/g' \
    -e '22s/sha256:2f9d5ab996c88f9cd149f3cc14ad42835b78f9cb0bbd1083e8eed772b98f7ae9/sha256:393f6c6b1706a735eef151607e6c65fcf40723b04aaad86de1575d2948fc63d1/g' \
    -e '23s/sha256:2c471f65b00e91fadd29bdd6c9da791b216bc908983c4c49a252b233fe0047fb/sha256:9876397abb29c4aab97fe32101ad06fb2f6dae68fc8aae415036eafc01819f4d/g' \
    "$wire" > "$work/rebound"
check_false pair 's/part(input, 0, form)/part(input, 1, form)/' 'divide#d.lemma.1' '61182a4437741fc92d3'

sed \
    -e 's/sha256:52737be49308cf7e9403c37d7fcd00b35c11da8ff5bea070001ebe1504f63343/sha256:62735ff7cfed46007202a3339e1bbe8738c68d6266b52d2fb93e48d0a42a925c/g' \
    -e '11s/sha256:d08253634badef1d6773e1d06a68573564e4cb86eceb6ca29b3c757888738b2d/sha256:a90224f29f17a51467e9e0dfcef031148a72f079559cd4a010fe891f8db72837/g' \
    -e '12s/sha256:7f0987598b2b46f3b6e3dafeef59b074134d36d85df27dd6e5cd570695a5dd97/sha256:e8806c9fc3f95e5c70af9b1fe3df5f6ed5bbcfed2513ce05aebfb156bcd1870a/g' \
    -e '13s/sha256:39a1feddf212f67f248baa711572a35d4759331a35dd1c528725ba50ed90618b/sha256:8d4c78c06de95437f2bbd6e640d9997effddfb63c1241affd845d8f8ca37bd66/g' \
    "$wire" > "$work/rebound"
check_false zero 's/input\[0\] == other\[0\]/input[0] != other[0]/' 'at_zero#d.lemma.1' '62735ff7cfed4600720'

sed \
    -e 's/sha256:52737be49308cf7e9403c37d7fcd00b35c11da8ff5bea070001ebe1504f63343/sha256:ac6da64bab16da13f23179208c9b5d8586ba3ead0954df698adb48388f8e146b/g' \
    -e '14s/sha256:1ca272063f22846777702f9bfc02d1393421e576442a1b5dfc0abae962c0d2b4/sha256:602a4c46be2d44081030c5a9518dc2abfd622f53fd81843054f5f2989d18c590/g' \
    -e '15s/sha256:5214c399f3f4391fc16492c8434078c5b1a92aa064191ce94a166511746e972d/sha256:a54f0515601dcf2387d52c4d7ac5b65469f258800787da9cde9fb39a2ba2c956/g' \
    -e '16s/sha256:cfb114c870071d22ebe7e10d64311e3bf6c25c4b7a9a1427e9ac95666a2b4f97/sha256:bae4f8e81cd328e599aeda448b34e47ff0f03e985172c9121700ac513b6c45eb/g' \
    "$wire" > "$work/rebound"
check_false finish 's/requires n == out.len()/requires 0 <= n < out.len()/' 'finish#d.lemma.1' 'ac6da64bab16da13f23'

# Keep all unproved goals in the ordinary hex archive open by ID.
module=$kit/libraries/hex
"$driver" lock "$module" > "$work/hex.lock"
cmp "$kit/locks/hex" "$work/hex.lock"
sed 's@model/13 archive-coverage-v188@model/17 archive-coverage-v196@' "$pins/hex.pin" > "$work/hex.pin"
refuse 3 "$model" "$module" "$work/hex.pin" --build-checked
cmp "$pins/hex-v17.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 20
echo 'Verified thirty-three claims, rejected five false variants and confirmed the 20 open hex obligations.'
