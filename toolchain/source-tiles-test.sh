#!/bin/sh
# Pair updates, prefix preservation, first occurrences and closed examples.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tiles.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v19
issue=issue-model-selections-v19
check=source-model-selections-v19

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

# Compare ordered identities with independent S0 releases. The selection
# methods and all requested compiler outputs are checked separately.
verify_package() {
    source=$1
    name=$2
    count=$3
    pin=$pins/$name.pin
    wire=$work/$name.wire
    "$driver" lock "$source" > "$work/lock"
    if [ "$name" = hex-v19 ]; then cmp "$kit/locks/hex" "$work/lock"; fi
    refuse 3 source-model-candidate-v18 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v19 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/19","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$5"
    "$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
    grep -Fxq "$count declared library source proofs independently replayed." "$work/replayed"
    for action in build build-checked; do
        "$d" "$check" "$source" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$source" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
    refuse 1 source-model-selections-v18 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
    sed 's/"method":590}/"method":390}/' "$wire" > "$work/wrong"
    if cmp -s "$wire" "$work/wrong"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    test "$(grep -c '"method":590}$' "$wire")" -eq 1
    test "$(grep -c '"method":591}$' "$wire")" -eq 2
}

verify_package "$pins/tiles" tiles 50 'tiles::unpack#s1.invariant_preserved.2' \
    d3902f3e957f91082b5dfde91da8cdbd03144106e43775eca612f5539399c7fb
grep -q ' extended_prefixes 1 pair_exits 2 interval_hits 0 paired_outputs 0 full_conversions 0 fault_positions 0 intact_suffixes 0 closed_records 0 ' "$work/report"
verify_package "$kit/libraries/hex" hex-v19 255 'hex::decode#s20.invariant_preserved.2' \
    cbf13013f76d837b36c5c5c4de164b8e44cfac931218e8281d65d247429288a8
grep -q ' extended_prefixes 1 pair_exits 2 interval_hits 1 paired_outputs 2 full_conversions 1 fault_positions 2 intact_suffixes 2 closed_records 1 ' "$work/report"
for method in 592 594 597; do
    test "$(grep -c '"method":'"$method"'}$' "$wire")" -eq 1
done
for method in 593 595 596; do
    test "$(grep -c '"method":'"$method"'}$' "$wire")" -eq 2
done

# Each mutation gets a fresh lock, pin and complete selection binding,
# including both goal identities on every changed line. Reuse only the
# original method choices. Check refusal at the exact changed claim.
check_false() {
    root=$work/$1
    cp -R "$source" "$root"
    sed "$3" "$source/src/$2" > "$root/src/$2"
    other=$pins/${name}_$1.pin
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    test "$(grep -c "$5" "$work/rebound")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$6"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open $4" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

source=$pins/tiles
name=tiles
count=50

sed \
    -e 's/sha256:33860781c6a966ef8401abba5120678705e6f70052e5816a2905be1dddb613bb/sha256:f30e741c817241938f4e0b72a3c4f968de02af4a31963d328aadbc8f40531063/g' \
    -e '26s/sha256:e1242303b3ebb04da7290f86dabb57fbf98ebd5af61cedf923454e15f47fb6c7/sha256:af91db939dcfd423e2f4228acfb0d6f49af89f9991d9baf62c70cf5964c2084f/g' \
    -e '27s/sha256:fdaef0f7985dd92fe2f0ea104ac0cb486a08712a66cc1ad52a1504b1f3174736/sha256:19c4793832ded3dacd58b6564c4d738e9027897c6594195378e96d8ff47044e4/g' \
    -e '28s/sha256:e3f5711a319c40b902778788c0dfab73970fb8b7a6632ad63a32ce903be13610/sha256:f10fcb9591998c11c854f652357021e71905ceba94b0e4a3825efd14cbcde011/g' \
    -e '29s/sha256:468f645f2d67bd9ac7c47ccdbbf2a80792fcb7e502ef4467105add6b340366f6/sha256:2aabc1eb979e6bafc160a6a0b703d925053fee4e50b0378d9d3b31412b9b2927/g' \
    -e '30s/sha256:c4a76394f98b66ea145b05d035b78c2572f222aab94a9f326929873d07c07a88/sha256:c7c7c400933b4e7e30c8a7e69aca5f521431e07884a9ac3f2a52d31b73290795/g' \
    -e '31s/sha256:149b42ca04ec9d5ed32483ee98c6f2e7d99d1a5c9938da17565ba9bb06d2c105/sha256:77d4a74ed48414f390e199a054f1f3354c0fbe0966b605500a6687ffe86db3e9/g' \
    -e '32s/sha256:9cc3819dc9c994fc612b8a121961736fab3dda992d1f44b7cb5e334ae5c2a66f/sha256:7d812177951deccd658dc6982615501636c925d09215355b51841273d3a1ca34/g' \
    -e '33s/sha256:40723ac10acebd78f79fc739f8deaa2901a929e0fb228a6d1f0b0f49f31273f0/sha256:9e96b5b1b4f126efa362e19a77ab92f3dae1ca51d2a61757a36f000cae8176d9/g' \
    -e '34s/sha256:36cd77c02fff64e96e8e8b4d00d6385bd2aed593253d50ba6c767356f6791506/sha256:ac0a03b67b37409b354ece704b9992a440c7fc0aa26d40f53ac7f28621b1ce99/g' \
    -e '43s/sha256:75e2c4964d66924da9d03feccc0ea38a9a6ebe27741a1e90a210a4055d56e2c6/sha256:582e0dabecc0b2f80832153b642224c45c36abd21023b0febc3022c62ba666ee/g' \
    -e '44s/sha256:0a0295bcbbd8768e14da0d554b55c30b38562ba226d51547ccc8880547abd245/sha256:36a0cab194e6d7b2316063bbbd35598d6c80147aa3cbe9c5e250e2299619509e/g' \
    -e '45s/sha256:47d914286910d18e80356764061eefc416ad037f5f3cae98499efcd3583f0f3d/sha256:d75bb1bfefdfc9c39531fd542ad0cfab978b460eaa7c02c09536beaa0cf7f712/g' \
    "$work/$name.wire" > "$work/rebound"
check_false swapped tiles.mkt 's/16 \* high + low/16 * low + high/' 'tiles::unpack#s1.invariant_preserved.2' \
    f30e741c817241938f4e0b72a3c4f968de02af4a31963d328aadbc8f40531063 590712e6e66f92485c68f8586c677f9baa98e03f7f92625fe76aa0dbb10731c4

sed \
    -e 's/sha256:33860781c6a966ef8401abba5120678705e6f70052e5816a2905be1dddb613bb/sha256:9dd094a2fd7ef7aab091d2db05e1cc3e4404055b5e189921a8c90d19f1eae33d/g' \
    -e '40s/sha256:8727ce4dbb2b935ab9147072c193be1eda76cab09458e6b58ca0685ffb59840b/sha256:2be667e35613e9e1b3f6e2905a63117a6a1d726cf120ef67c868c3640de1554f/g' \
    -e '41s/sha256:473698c82cdabf949731c2679a8aff5f58a8eee75993c3004ac4a28c26afbdeb/sha256:393e82363af3411d1b3a6ad92e73b7804966349f3b59a966c06d336b94bc8470/g' \
    "$work/$name.wire" > "$work/rebound"
check_false last tiles.mkt 's/at: at + 1/at: at + 2/' 'tiles::unpack#s25.postcondition.1' \
    9dd094a2fd7ef7aab091d2db05e1cc3e4404055b5e189921a8c90d19f1eae33d 97174cf159e36f66a4ceee825e8526915bc73c3f0c6de0b4ddd4b78258c974a8

source=$kit/libraries/hex
name=hex-v19
count=255

sed \
    -e 's/sha256:d86301e07091afd7bad9cf0ebf322af95c0d187dfee1536e518b8b6cb09e7977/sha256:3db781136c38f5738646ea88f13fe9e43cf849a81757af49b9912295cc853ab7/g' \
    -e '215s/sha256:3028b83acd7c4baea25f252bcc95c3914e99ab4e1e22bb97436e21f257c31b19/sha256:bcb8cb0ab5247ff560294c1a227ad8126b06834f00ed14926c7a460a9cf0f397/g' \
    "$work/$name.wire" > "$work/rebound"
check_false first hex.mkt 's/b == Some(0usize)/b == Some(1usize)/' 'hex::lowercase_policy#s10.assert.1' \
    3db781136c38f5738646ea88f13fe9e43cf849a81757af49b9912295cc853ab7 86b339437559fd6b21bf1d5a8a3992870919105136e7ac0a45fadd8ac5713aca

sed \
    -e 's/sha256:d86301e07091afd7bad9cf0ebf322af95c0d187dfee1536e518b8b6cb09e7977/sha256:eee268d242d5ffb2c22adb254681b3ada55d70b374d27179e97a5e630a6e6226/g' \
    -e '217s/sha256:f4906b75e84b61865685e5b68f0c66ec57ae72ae903e30401a1f9b80a66a0b94/sha256:a31b51fbeae0cea1f056c46a9688893066b8cd0ee9aaab2f77b2a48f98b76c13/g' \
    -e '218s/sha256:304b21f6bf9e25ebac9836a3bb8e1282381a71ba14046fd2da92fa30b76d4f54/sha256:bcaee6e0c54c9d2f8f2faa7b51bf53cca8f7d6334780bc2ac0537dc66e57c49b/g' \
    "$work/$name.wire" > "$work/rebound"
check_false upper hex.mkt 's/00010A0F107F80ABCDEFFF/00010a0F107F80ABCDEFFF/' 'hex::corpus_and_case#s9.assert.1' \
    eee268d242d5ffb2c22adb254681b3ada55d70b374d27179e97a5e630a6e6226 3b966284b95b37d66a6e08dcd2d50e852fb14849fdee4ba6b0772d822ae4650a

sed \
    -e 's/sha256:d86301e07091afd7bad9cf0ebf322af95c0d187dfee1536e518b8b6cb09e7977/sha256:2a041aff818d6a7bdb31881e420ddcf6fde9d71fb8b9b07ad64284cbfc699b39/g' \
    -e '218s/sha256:304b21f6bf9e25ebac9836a3bb8e1282381a71ba14046fd2da92fa30b76d4f54/sha256:3715f8dce233d1372de46f418ace306475c498dba3342d8d1541f9f2ce78df88/g' \
    "$work/$name.wire" > "$work/rebound"
check_false mixed hex.mkt 's/00010a0F107F80aBcDeFfF/10010a0F107F80aBcDeFfF/' 'hex::corpus_and_case#s14.assert.1' \
    2a041aff818d6a7bdb31881e420ddcf6fde9d71fb8b9b07ad64284cbfc699b39 7f5bad7010ff9286ee0470614f54a2bb29dd3a1ddef2ca6c9afaf586d2cfe25c

sed \
    -e 's/sha256:d86301e07091afd7bad9cf0ebf322af95c0d187dfee1536e518b8b6cb09e7977/sha256:cf5b73aeb999e64d65ee141dca83bd73232b52d0ecd0d12bd4dbd33072dbaf13/g' \
    -e '222s/sha256:fe5c7bd043ee32248fb98c6fa4a2bd88546b27be1fb74198f15592337e9c4654/sha256:4768524386e56794a7661e8957b9522b599943dede2f97b5f7d9d2fdeae27e7f/g' \
    -e '223s/sha256:f42d7a179bb90bdb5e732eb432fa56f71028d8cf6fa0d10b23d39e0b604e5812/sha256:c0d2962111252d30b681e02e2726e4a38eaf92a899c81c4e43ce50b5401cdd0c/g' \
    -e '224s/sha256:826d56a3d18f5a241503a8c75f9368f9cdf1fac9b813489524a521fc389615a1/sha256:a087305abfa1fade45fc9a911f38a99d88cab2180662e9109eab88a3d0f0aad2/g' \
    -e '225s/sha256:09f88094906e0a2d42625a4eed4e581faa4729c420d50762c2113c0fccb8f771/sha256:8b2c85db2c83052f130a29c3a91a78aa86ee51feda6b2762a53451b464d25fc2/g' \
    -e '226s/sha256:64898854e44c30e2cceba97342a94cb2d4c6e2235b81fe3db707948503eb1ff6/sha256:2dd30cc8a1d7ad3f8d4cc4fa611bf1274054dd9650fb02a92843519799b17f2e/g' \
    -e '227s/sha256:89e6f3881f00cb8ec075f4a9461e1b832140968f924ef0071a38943d0faf2ad1/sha256:12c070165490d8a610c646b6dd48fcb5ebc39951161a369ca88777c3a1181968/g' \
    "$work/$name.wire" > "$work/rebound"
check_false offset hex.mkt 's/InvalidDigit, offset: 5/InvalidDigit, offset: 4/' 'hex::invalid_input_preserves_completed_prefix#s13.assert.1' \
    cf5b73aeb999e64d65ee141dca83bd73232b52d0ecd0d12bd4dbd33072dbaf13 58891aa6bde215fd4ad0cec1c3720a7a1fc27fa80ad00bbcf7ffebee0ec967fe

sed \
    -e 's/sha256:d86301e07091afd7bad9cf0ebf322af95c0d187dfee1536e518b8b6cb09e7977/sha256:be5d45cb2f65eff1b1b62c86f446390b747e251cfa4497639352fcd37dad6312/g' \
    -e '223s/sha256:f42d7a179bb90bdb5e732eb432fa56f71028d8cf6fa0d10b23d39e0b604e5812/sha256:1a9a544a02124ec4a7b34a58b87d8c4dceffdadcda87883db9f22bb5acc41437/g' \
    -e '224s/sha256:826d56a3d18f5a241503a8c75f9368f9cdf1fac9b813489524a521fc389615a1/sha256:b035cd378ef9dc7e74a78482ea8a097b4e48251b5c2b614433a94d0c46d32284/g' \
    -e '225s/sha256:09f88094906e0a2d42625a4eed4e581faa4729c420d50762c2113c0fccb8f771/sha256:63d481918913e9c159d69046df96e18d9f5b23abeb77c47ff1f6887bdfa3740f/g' \
    -e '226s/sha256:64898854e44c30e2cceba97342a94cb2d4c6e2235b81fe3db707948503eb1ff6/sha256:9339f2d4f170d4dedcf34445a7f7c7a882294210b2efab01f67f1553ecab50a7/g' \
    -e '227s/sha256:89e6f3881f00cb8ec075f4a9461e1b832140968f924ef0071a38943d0faf2ad1/sha256:d6d76bfc76ca1a02f84200f36519f122d730b31ea7b00fa98a282ee0ebee3d26/g' \
    "$work/$name.wire" > "$work/rebound"
check_false suffix hex.mkt 's/\[171u8, 205, 238\]/[171u8, 205, 239]/' 'hex::invalid_input_preserves_completed_prefix#s14.assert.1' \
    be5d45cb2f65eff1b1b62c86f446390b747e251cfa4497639352fcd37dad6312 801b7f335061108591993044ac8747aabb1cec089479226b2e5032d0115060ce

sed \
    -e 's/sha256:d86301e07091afd7bad9cf0ebf322af95c0d187dfee1536e518b8b6cb09e7977/sha256:92f4c686816e5036c99c79958c5d871e3f0c172ed7b8c9547161368d2ea1f4a5/g' \
    -e '248s/sha256:003431f68c80766ae1d38a2ffac9347fc5b3a059cb85cee522611e237ede2bec/sha256:07f72a4f880a11d5058b390fb3af96f65f914e98c3d87ff2baa3eca1e59dc6e9/g' \
    -e '249s/sha256:a922f84b0a344a7ebbaec11234abd1576dd121db30f38c37dd899b77a2dd50fd/sha256:9145dad39dc4d2f5488ab20d894b8c417599337c0f0fcfdffd789e373e541eed/g' \
    "$work/$name.wire" > "$work/rebound"
check_false closed hex.spec.mkt 's/decode(b"A", \[9\] => \[9\])/decode(b"A", [9] => [8])/' 'hex::@example3#d.example.2' \
    92f4c686816e5036c99c79958c5d871e3f0c172ed7b8c9547161368d2ea1f4a5 82d974ccc6ee3613fb675220eca9a790e15618c3993c8afa9b00d5c065309e19

echo 'Verified all 50 tiles and 255 hex claims and rejected eight repinned false variants.'
