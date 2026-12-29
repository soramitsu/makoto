#!/bin/sh
# Joined record projections, shared integer calls and conditional endpoints.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-gauges.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v24
issue=issue-model-selections-v24
check=source-model-selections-v24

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
    refuse 3 source-model-candidate-v23 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v24 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/24","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v23 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
    # The wire accepts method numbers up to 967. Parsing a number
    # inside that range never grants access to an unselected rule.
    for method in 439 499 721 723 732 967 968 999; do
        sed '8s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/gauges" gauges 39 'gauges::chain#s30.postcondition.1' \
    5f0bf2435ed3d1adef2833028bfee17c738f0ac68c7c638d34b9b4eee3dbf427
# Select each new checker directly, then reuse those choices with the changed sources.
sed \
    -e '8s/"method":[0-9]*}/"method":722}/' \
    -e '11s/"method":[0-9]*}/"method":723}/' \
    -e '25s/"method":[0-9]*}/"method":729}/' \
    -e '27s/"method":[0-9]*}/"method":725}/' \
    -e '28s/"method":[0-9]*}/"method":726}/' \
    -e '29s/"method":[0-9]*}/"method":726}/' \
    -e '30s/"method":[0-9]*}/"method":727}/' \
    -e '31s/"method":[0-9]*}/"method":726}/' \
    -e '32s/"method":[0-9]*}/"method":726}/' \
    -e '33s/"method":[0-9]*}/"method":724}/' \
    -e '35s/"method":[0-9]*}/"method":728}/' \
    "$wire" > "$work/full"
for method in 722 723 724 725 726 727 728 729; do
    grep -q '"method":'"$method"'}$' "$work/full"
done
"$d" "$check" "$source" "$pin" "$work/full" > "$work/full-report"
cmp "$work/replayed" "$work/full-report"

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

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:0e9011bbefc74b73073c389b5f4b67b8c42d8c827dcae097351a3ef568ee3b73/g' \
    -e '5s/sha256:afda7072aa16d656c008d8d7d0b8f7bda4ccf658f4e31292e63e35bcf291e507/sha256:f576224f323f809709a099ffb2be2350f462795b2968f9242ea629c3cefd994e/g' \
    -e '6s/sha256:d98de456c405b337fe2a084cd292aa685636075f25e45d5436e29d0a6ce479a7/sha256:389a309ec237afcf7ed31b9d8798b0bf3441b1bcbec75a94cda4554abd85e0cc/g' \
    -e '7s/sha256:ae5f71c66950a8d0442fc0bf256d6ff920d9b4bc274c492ba73067ef75dea6d7/sha256:c6db195f85d6a5e3c00815a8d87fc48e1b0ee9a2b13a85b3b5e5464a93ab9e55/g' \
    -e '8s/sha256:d9223e3b42207374d3a93ed408f3b03ac6a359bd3d412672cb10958655e40ec5/sha256:67356a20fbe8cbbd2a7cca6acb4c4220efc4e19cd8d4a23405805b52b50676b1/g' \
    "$work/full" > "$work/rebound"
check_false edge gauges.mkt 's/input.start < v.start/input.start + 3 < v.start/' 'gauges::chain#s30.postcondition.1' \
    0e9011bbefc74b73073c389b5f4b67b8c42d8c827dcae097351a3ef568ee3b73 2cafdd8469195d08c373fd2f50562865dfab34e48f00c8300af2f0b472b14106

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:f7da2778f0c4b558eb7fb8a7443e8559d47df9e16868f5740bb4695ab41da94a/g' \
    -e '9s/sha256:61cf99f4f3a0462f34fa399017008225bd9230573c93b7251e952012bc908437/sha256:8ac7b32b641c9fdbc1580bef90c0946cbeffc673f07a7e96547bd75d110399ea/g' \
    -e '10s/sha256:f14cd7c98780ee588c4a711d72a17815fcc26722ca325f9da6f006031d26b492/sha256:49aa2984165abacb0f17923e513f196c6ea393753905380f445e3ef74f55f88a/g' \
    -e '11s/sha256:87b0448cb31f8b050ee5d89a3d7729b74266f4fd6b9e24dc5694fbc311be7fac/sha256:97957f43db199172d8e50573de1f79f8334f68b4f7f99ecdd4457fea34cb22c8/g' \
    "$work/full" > "$work/rebound"
check_false inner gauges.mkt 's/input.start < v.raw.start/input.start + 3 < v.raw.start/' 'gauges::packed#s23.postcondition.1' \
    f7da2778f0c4b558eb7fb8a7443e8559d47df9e16868f5740bb4695ab41da94a 4fce560c44df84637edba589430fb4d12555f36c6ec0d50322a68736ddb9c6b4

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:1d1d8c18663b9a0e72ff3bc0cdcb52ba98b116887f93ba50914b733190d3ed9d/g' \
    -e '26s/sha256:c0661a91d50f7c1eef03d261a9a064bec98b444750f27444ba25b8800d2a5b8d/sha256:5dbe336267c5199f4febc4fda4e8a83419055826e677dd076be3c6a55cbf6dd6/g' \
    -e '27s/sha256:a6930a85834f3bc248934d3584c93d68689d0ce503240c5f6e301b2cebda732e/sha256:763c4b5ef1ca56a1dfac67aaee9fd36f5a47d62dfadbd5bd1dab1bc978c3b88e/g' \
    -e '33s/sha256:d23e53b95bf74e97fc8a85e375a8c9af47250bf9aa09a37a6d150d762923a035/sha256:7ae4cf6c3ec74a8f00e866866e109bdd25fa509e478ebda95261396c2b4c83f1/g' \
    "$work/full" > "$work/rebound"
check_false width gauges.mkt 's/(at + 8) + width(n as int) + n,/(at + 8) + width(n as int) + n + 1,/' 'gauges::fill#s25.postcondition.1' \
    1d1d8c18663b9a0e72ff3bc0cdcb52ba98b116887f93ba50914b733190d3ed9d ade0e39750b89c698c49238dfb6dbaa8c62c45372b1b4034af95cab9fc79bd80

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:8bf616dae1df274a2e5c2f5e110040fb3f7ba292a49d5eff85b41f11bca30f15/g' \
    -e '26s/sha256:c0661a91d50f7c1eef03d261a9a064bec98b444750f27444ba25b8800d2a5b8d/sha256:eca0fe25f11853b5173a81d9a221ee487ab11e23612e5375c6fca278c0b0b3ee/g' \
    -e '27s/sha256:a6930a85834f3bc248934d3584c93d68689d0ce503240c5f6e301b2cebda732e/sha256:16984fba6cff2cf1a252fc14da6e58939e12ec03b33eea3d23327848dc8a210b/g' \
    -e '28s/sha256:0d123d7e6ee339225d09e9791ee56918b29e0993546ddd7862b6d7fcb8a0c835/sha256:3fc000367958b30dd0016500f33404248aac6ae55a1dc62ef36916ff17d4908f/g' \
    -e '29s/sha256:d27445971205f9e387909b2d4c6c1c30f9efa17f363e82e167a9923c82ca0777/sha256:792d761ced8d066d039513907720c0771f38e28b4b8aaf0f90bcdd2fa7ddd245/g' \
    -e '30s/sha256:58f84f7d9c290e194702e51726c547d2d1af651e87ccaf0492f36443ebc7ea6f/sha256:7edd9780e4896c03ff1e3f6afc87f7046033fc2bac37e783e99ccbae3a42ed88/g' \
    -e '31s/sha256:a3b299594bfe00d62da3fc2cfe8e75d7dbbc5b928d698e568775492f0899f098/sha256:a33ff9ed9fc55c29c3ada9378f663098fd2ca12ed1be072a36bda9ad17e75564/g' \
    -e '32s/sha256:b65b79788512c7cc67b58887396b10e07a3d9ae8483adef46b91ef26c6c7ec78/sha256:90b9a1deb0524a9848eaab5ce2dadd39e94af1ee46c7950452cbbf6a0e990ff1/g' \
    -e '33s/sha256:d23e53b95bf74e97fc8a85e375a8c9af47250bf9aa09a37a6d150d762923a035/sha256:ab5f17a93d548aa3c89686f3b56200a5062ea64c979c148255b45d5ccd73bd23/g' \
    "$work/full" > "$work/rebound"
check_false capacity gauges.mkt '/fn fill(/,/^}/s/requires at + 24/requires at + 0/' 'gauges::fill#s12.postcondition.1' \
    8bf616dae1df274a2e5c2f5e110040fb3f7ba292a49d5eff85b41f11bca30f15 0ded8c306e9deddfd350534d039db4a45ce8fc7e92f0aa868bb4748200d7620b

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:4cbdedd159330a4ef83f8d4ac5d023cda57d6d2b12d9fafc37b7280f1540bc12/g' \
    -e '26s/sha256:c0661a91d50f7c1eef03d261a9a064bec98b444750f27444ba25b8800d2a5b8d/sha256:25be01bf9652651ee7f981dceae23994947fc88d215a342faca5fb8e0b6af832/g' \
    -e '27s/sha256:a6930a85834f3bc248934d3584c93d68689d0ce503240c5f6e301b2cebda732e/sha256:a5599684d214ad19ad86ca4f8f1f8c78ccd38cf9eb4ab0c4dd1b70f843118837/g' \
    -e '28s/sha256:0d123d7e6ee339225d09e9791ee56918b29e0993546ddd7862b6d7fcb8a0c835/sha256:aeba9fdb7851576fb824de1f43ef99bc6cfac1bd22a428d21b9b9c5ea20f3138/g' \
    -e '29s/sha256:d27445971205f9e387909b2d4c6c1c30f9efa17f363e82e167a9923c82ca0777/sha256:4bf0085427559527adffaccc83f5260219ca6035cf3f4007f85aa6ff562b669c/g' \
    -e '30s/sha256:58f84f7d9c290e194702e51726c547d2d1af651e87ccaf0492f36443ebc7ea6f/sha256:2dc6bdd1fa15d79a9b5cf73e45ae59ae4321f4e98e2ebcb7925814171d4cf63f/g' \
    -e '31s/sha256:a3b299594bfe00d62da3fc2cfe8e75d7dbbc5b928d698e568775492f0899f098/sha256:cde2aa872a95d9965a5dc88199bc08e4b918cdbeb5db6c2e6ddaa3207dfee956/g' \
    -e '32s/sha256:b65b79788512c7cc67b58887396b10e07a3d9ae8483adef46b91ef26c6c7ec78/sha256:7f9849be06d8b3f9c7f2770e0cd82b653d00fed108862bd097b46ed29a4b7f62/g' \
    -e '33s/sha256:d23e53b95bf74e97fc8a85e375a8c9af47250bf9aa09a37a6d150d762923a035/sha256:4e4115ec9b8ac4e3a625d647bfe4c2d6401883f1b5b8d4984907cdb33a81eb39/g' \
    "$work/full" > "$work/rebound"
check_false short gauges.mkt '/fn fill(/,/^}/s/requires at + 24/requires at + 8/' 'gauges::fill#s15.precondition.1' \
    4cbdedd159330a4ef83f8d4ac5d023cda57d6d2b12d9fafc37b7280f1540bc12 a7140a9efdb41a46dfe19e0a455129871620a8c41a02d014cf7787008a3ecb1a

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:4e317ad7abc119c14591a76f102ee6400403b7f05f8c95f60a6ba298b3598857/g' \
    -e '29s/sha256:d27445971205f9e387909b2d4c6c1c30f9efa17f363e82e167a9923c82ca0777/sha256:13b6c597cc344bb3ce45f8f32530ec251f85cfda09faf75cc6845accccb2a052/g' \
    -e '30s/sha256:58f84f7d9c290e194702e51726c547d2d1af651e87ccaf0492f36443ebc7ea6f/sha256:95b912d9d3e9d1d3bccc5d09c65e7d4470791a8589fe0291757635607a58731a/g' \
    -e '31s/sha256:a3b299594bfe00d62da3fc2cfe8e75d7dbbc5b928d698e568775492f0899f098/sha256:67010902a22e887ba653ac1f66a69ab70745163a1c4883ff7a22301afff796d5/g' \
    -e '32s/sha256:b65b79788512c7cc67b58887396b10e07a3d9ae8483adef46b91ef26c6c7ec78/sha256:7ac052259f5896e13d44ceb1ab2343663387695e3f1cb48f41a4896854c53809/g' \
    -e '33s/sha256:d23e53b95bf74e97fc8a85e375a8c9af47250bf9aa09a37a6d150d762923a035/sha256:6b60769a4e56cc1832ac76b16a189765af993d64bff330aa895dd141eefd01f5/g' \
    "$work/full" > "$work/rebound"
check_false prefix gauges.mkt 's/let expected = slot + 8/let expected = slot + 7/' 'gauges::fill#s18.assert.1' \
    4e317ad7abc119c14591a76f102ee6400403b7f05f8c95f60a6ba298b3598857 bcd4d3b9916e173768c27796955a277ff720f6c36d80acff4f8e6b96c40ccd45

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:df8f86d7dd7900455649413a9d7d57938730f257ededfbe7d2c18a4c2e942e26/g' \
    -e '35s/sha256:0578b59f0734dc905a96cbd316bd985398eb6229eb8076d5116bb4ac3db37a3d/sha256:3006f304afa22badc8b5423af0918efe599a677857d18f3af3697ce4dd1cd068/g' \
    "$work/full" > "$work/rebound"
check_false length gauges.mkt 's/assert next == Some(expected)/assert next == Some(at)/' 'gauges::exact#s7.assert.1' \
    df8f86d7dd7900455649413a9d7d57938730f257ededfbe7d2c18a4c2e942e26 027ad03394f06b9eae1941ea1623679f2358e0941cd0f5e5fa4210f59347bc1b

sed \
    -e 's/sha256:c96065d360cb29f27c5f943ebb60554b035b9ee8bf6c1a192cb951140ae77031/sha256:9f92bf64d26469adeedd810b0096236755859bd472dfc9a0eb253be14494295f/g' \
    -e '24s/sha256:843783774bf09fd40a2dcdb88965b95afaa521f7a9c196480b61af9b1711c699/sha256:f96045e3b676d0bbfca422ebbfa84cc4266bfc65ad157688f10f2b229d4ad03e/g' \
    -e '25s/sha256:69f0782b4947ba757e052ca46c86e88f3252151d9d381506d331aa3c29c8428b/sha256:ca7ae73a49890fad921c331ca23ab438d96b11a5273fbe1269cbfef11057e29c/g' \
    "$work/full" > "$work/rebound"
check_false producer gauges.mkt 's/Some(at + 8)/Some(at + 7)/' 'gauges::count#s2.postcondition.1' \
    9f92bf64d26469adeedd810b0096236755859bd472dfc9a0eb253be14494295f d45a5dc211271aa171f991a81d7cf3d9c906de213e697114710a49f61e42bfcb

# Check the complete linked root. Its retained claims cannot authorize emission.
module=$kit/libraries/iroha_version
"$driver" lock "$module" > "$work/version.lock"
cmp "$kit/locks/iroha_version" "$work/version.lock"
refuse 3 "$model" "$module" "$pins/iroha_version-v24.pin" --build-checked
cmp "$pins/iroha_version-v24.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 7
echo 'Verified 39 claims, rejected eight false variants and confirmed 7 open iroha_version obligations.'
