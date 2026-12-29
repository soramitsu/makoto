#!/bin/sh
# Byte read comparisons, declared variants and guarded frame conditions.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-thresholds.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v30
issue=issue-model-selections-v30
check=source-model-selections-v30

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
    refuse 3 source-model-candidate-v29 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v30 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/30","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v29 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build


    for method in 789 790 791 792 793 794 795 796 967 968; do
        sed '1s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/thresholds" thresholds 47 'thresholds::band#s5.postcondition.1' \
    46d9ddec71b6d2a8289c2f0605acfd299f2514caabe8b7b0c9e11b8dd1cb3e74

# The nine enum equivalences require the new profile. Other obligations
# also admit older methods. Exercise all six explicitly on this source.
test "$(grep -c '"method":790}$' "$wire")" -eq 9
sed -e '17s/"method":[0-9]*}/"method":792}/' \
    -e '18s/"method":[0-9]*}/"method":793}/' \
    -e '19s/"method":[0-9]*}/"method":791}/' \
    -e '24s/"method":[0-9]*}/"method":795}/' \
    -e '30s/"method":[0-9]*}/"method":794}/' "$wire" > "$work/explicit"
wire=$work/explicit
for code in 791 792 793 794 795; do
    grep -q '"method":'"$code"'}$' "$wire"
done
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '47 declared library source proofs independently replayed.' "$work/replayed"
for edit in '6s/790}$/791}/' '17s/792}$/793}/' '18s/793}$/792}/' '19s/791}$/794}/' '24s/795}$/794}/' '30s/794}$/795}/'; do
    sed "$edit" "$wire" > "$work/crossed"
    if cmp -s "$wire" "$work/crossed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/crossed" --build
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

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:cf99f2dca7b58dea2287454a28b68f97b1a17edfecbfbb5d7be853d903f49aa4/g' \
    -e '2s/sha256:d34de4524833060962bc0e347f4a40f3cb40a805bd2a3a40a81af780815f3016/sha256:6a29fd1db256aad683be6b85e3ee8387ccc2f21b43b470401d18eae853edd358/g' \
    -e '3s/sha256:fa9cedcafd419e9bda70683ccd29af7e169371648605020fa365096de4a77435/sha256:1ffbb70c4162021c8d5b58c541cd61456ce094dd36f44a90db0a6aba54121110/g' \
    -e '4s/sha256:c016c53fc64990a05d90014c72542af0a23fa94c5f73c4c00c4662c131127752/sha256:d2b5b667ce2c1d019a7f8b96d15091083f75d265a44cddb84c92bbb5591d2d95/g' \
    -e '6s/sha256:4a66c4f528fd02cf9fca224c885968191cfae1bc79827f40cbe1f0c194ed5afb/sha256:2671ba7087f2b56fe089418c1a2cc7c3323c27d3931a5bfb9de998e78e5d622e/g' \
    -e '9s/sha256:48f5bca026800a65fdd1f934089a2cb75358242cac41f0edfcd773829c7d3831/sha256:8ff02cb7f200c0359cf038332fb88f2b1b393a69ce62b932b41d57c96fccce5b/g' \
    -e '12s/sha256:9bdd777ff1e4f1dea270ed07177cb37f724660a770ec760cbf9bac2afd2f37aa/sha256:0c2b9aa009430741c3c8e9b20f4c47d7839e481c12eb00475c4a1ffb72931f65/g' \
    -e '33s/sha256:9ec479279c1bb7e2ef18fa667c356cb3dd881a86f3872121e8a00800231b7d24/sha256:93bef75282fae2fa5a74c78f925d55656db17c3fd58921a5cf05c980dc5c3879/g' \
    -e '35s/sha256:1c1f53102e068e74a6b5eecebdef4855dc1a4abc08a24c4e1cab2c3a7b815078/sha256:d1d0fcda66f2274ec424bfd4573e682dea36fbfb005c20f11c21bffd1145d0f6/g' \
    "$wire" > "$work/rebound"
check_false variant thresholds.spec.mkt 's@(result == Band::Small)@(result == Band::Large)@' 'thresholds::band#s5.postcondition.1' \
    cf99f2dca7b58dea2287454a28b68f97b1a17edfecbfbb5d7be853d903f49aa4 371e0d38b4d8d2ec5e0920c7dff0185b4ce7af320feba18a547bb0b2bb42f297

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:7aca3314d794ea5e671a5e3367131c00b1338d3fff240925849aefb5cbe53fc8/g' \
    -e '5s/sha256:e62ff00a47cc0bc5405462707801d3a1fcc4deec4ae55a81326a896074b56376/sha256:d1761c2099de7ca8a7fdb00c21f19cbc2a92e68278bc33ee787cc4ce112f2a76/g' \
    -e '6s/sha256:4a66c4f528fd02cf9fca224c885968191cfae1bc79827f40cbe1f0c194ed5afb/sha256:409c329afd56d024a605036855bcbea9288f2a67294d9e1cc5b10b8529c0a926/g' \
    -e '7s/sha256:32007b2d62065e5e3a4d930f54e01d7b556afe13997307b2ac91178cdcec375d/sha256:8a21ce2f371fa3ba17eb601b61c345c3546f8c67da90f695711f41a324795780/g' \
    -e '8s/sha256:c6825d3161356d201134dd2ff288c901a8ba9bd868649d09f8487bf7d5f054f6/sha256:aab22c8f1e4e458494136433f7c3047ca3011b5f2cc18afb512a9415043c7d7a/g' \
    -e '9s/sha256:48f5bca026800a65fdd1f934089a2cb75358242cac41f0edfcd773829c7d3831/sha256:f5d4345079e42ea1335049306ead7e1240838f2892c5a374684259b6660d0c7f/g' \
    -e '10s/sha256:215fc4ed05ae645ca67823b01101857bb49c6c3e72aee98571b17f145f946272/sha256:00aa6cb548b3e5c9116b14863e2c2f5062bdf39a87aee1f9834a9bdaa5bfd2a6/g' \
    -e '11s/sha256:6dc8765ac6c65451102dbe9032d120f757004b978ca464b4e58d41fac9453b6b/sha256:3c46ef1676dc1393e72e4babe093bc8e71fd747d19bd2e01d00dd8c5fa026f7b/g' \
    -e '12s/sha256:9bdd777ff1e4f1dea270ed07177cb37f724660a770ec760cbf9bac2afd2f37aa/sha256:6341b949dec50f08f0258fa9f8caf0b301fa6a5eb6e5558e33009518a63ff7ce/g' \
    -e '13s/sha256:def32fa1f4c60e19cb24f7ce7339c644b24e6877379e60cf2beab08ea533fd88/sha256:78825719002cdfc3ce46bfcf0e6ad0d4ce9d59ae1827abae34c827c46ec1fdd5/g' \
    -e '14s/sha256:5f31b6c9eeb35e8d11ad22dc20a38938a4254b83f20d690f1a2a776c7c2bfe00/sha256:2976de0cea24dff9450654f406a7bdd87eb933c00c0992205d89bccc981eef3c/g' \
    "$wire" > "$work/rebound"
check_false offset thresholds.mkt 's@let n = data\[1\];@let n = data[0];@' 'thresholds::band#s5.postcondition.1' \
    7aca3314d794ea5e671a5e3367131c00b1338d3fff240925849aefb5cbe53fc8 8f210db616c006b84cc02f7b2763c971994e8a5cf3425944c13c221836a4a601

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:a02c335d0cbbd089b9e447887bf0b66d149f225d87253dfadd8a67c16f253dc1/g' \
    -e '3s/sha256:fa9cedcafd419e9bda70683ccd29af7e169371648605020fa365096de4a77435/sha256:400b0b990335ba72e7b20d29df0c63cb12ed863f73675eac88605e2b551d221a/g' \
    -e '4s/sha256:c016c53fc64990a05d90014c72542af0a23fa94c5f73c4c00c4662c131127752/sha256:83c1ea41271b2d8fa17a7d5b5235aa7bcf186ffb4d6615f381e609c11bdae662/g' \
    -e '7s/sha256:32007b2d62065e5e3a4d930f54e01d7b556afe13997307b2ac91178cdcec375d/sha256:252c7a5834cdbb78db072d1af2bc70b5878735fb983cc215eb44f2c9a5ff14bf/g' \
    -e '10s/sha256:215fc4ed05ae645ca67823b01101857bb49c6c3e72aee98571b17f145f946272/sha256:534a4371792c0685d317a19615cda1f301514d2fcff8d9f2776fdf8bea3dd277/g' \
    -e '13s/sha256:def32fa1f4c60e19cb24f7ce7339c644b24e6877379e60cf2beab08ea533fd88/sha256:7a25c309fe5a7717c6a1e14846203a3528bb144dda5798e77f61944b1de93908/g' \
    -e '33s/sha256:9ec479279c1bb7e2ef18fa667c356cb3dd881a86f3872121e8a00800231b7d24/sha256:7e2d7a568f4ad5acfb807fd341fd5cef389b4a873f1f93253dd86a5d52afbd54/g' \
    -e '35s/sha256:1c1f53102e068e74a6b5eecebdef4855dc1a4abc08a24c4e1cab2c3a7b815078/sha256:06b19f7cc81796f666d247f4c0ab130250442fd1a415bd7c24b717f581a01b6c/g' \
    "$wire" > "$work/rebound"
check_false lower thresholds.spec.mkt 's@(12 <= data\[1\]@(11 <= data[1]@' 'thresholds::band#s5.postcondition.2' \
    a02c335d0cbbd089b9e447887bf0b66d149f225d87253dfadd8a67c16f253dc1 66df8e257e473bba9f0764db6bd5c564a534a0244b0852a620858e2c94a29526

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:39fc1e051fb63898e7c6fa33db2161f88b33831f434d9cc9925be439385a4279/g' \
    -e '19s/sha256:f0b39fd7db75a0bb9c6c8b904905fc9a3cac97b2a61762d659faae09d64f5d94/sha256:e746a4a9d73c47be2f3bdaee188a0f7084428d93b63e58a507898f0854e11f6b/g' \
    -e '37s/sha256:b7ab5d9b49ec58b2fe2d2539787cd5d9b64d2e81177f5936be067621afd448e8/sha256:a4552e9a5a416cdcc509df275eefb5d4a834c652cbfd7e9a1a44ef8988f20cb3/g' \
    -e '39s/sha256:e081b432feb6abf93b9b25bc3b2518b52a7efc3b9fe0153c28ac0d4e8140a60f/sha256:46bb30c72156c2f9cc0f541b21468465a424cc065d9cfca150ff58c9f08a53c0/g' \
    "$wire" > "$work/rebound"
check_false frame thresholds.spec.mkt 's@out\[i\] == old(out)\[i\]@out[i] != old(out)[i]@' 'thresholds::leave#s1.postcondition.3' \
    39fc1e051fb63898e7c6fa33db2161f88b33831f434d9cc9925be439385a4279 d990fe3af17ebe279b3d55d090e02a562767a121d7d005465a709cb68a18e9dc

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:466ecaafe1a1a73f2b524812c20e88a59a7ec9455e9444097b0a5bfb62dc23d3/g' \
    -e '15s/sha256:23baac2ca61d215bbad8a293406a84d708664f1ec67647eac6b19a5d96849700/sha256:7d811116e8c6b23678b28d41df0f84ecdd62dd20c0fa4200b5ed3211d1af02e7/g' \
    -e '16s/sha256:d1aae7d26399d2a43fb90c9d4a3d0ddab60316a8d9edbe3bcbcf6b0c4e60205a/sha256:f396cd6b9460ebdb5c838f40cce92a6a0458c068421815de5a212b9937d66c6c/g' \
    -e '17s/sha256:0d9bb598400bdb0eda4295be67b168e8ad1ece808abf9008252a6a27a0e11351/sha256:6e81d7c7ce284829d2f3dd23a97f1b56a11f5b8743275bfd67a6b0bc7eae5ab6/g' \
    -e '37s/sha256:b7ab5d9b49ec58b2fe2d2539787cd5d9b64d2e81177f5936be067621afd448e8/sha256:fa0d0548a52fb0674320bc284ec280b4dbf81dfb36025542a6e74909b8a74092/g' \
    -e '39s/sha256:e081b432feb6abf93b9b25bc3b2518b52a7efc3b9fe0153c28ac0d4e8140a60f/sha256:7e169c4027c2ec6bd4cdfb97130aa8f52f8b05dc11323423823a3ec2533a735f/g' \
    "$wire" > "$work/rebound"
check_false guard thresholds.spec.mkt 's@ensures result.ok ==> 0 <@ensures !result.ok ==> 0 <@' 'thresholds::leave#s1.postcondition.1' \
    466ecaafe1a1a73f2b524812c20e88a59a7ec9455e9444097b0a5bfb62dc23d3 9eed9aa64a9b259297ddb6a961c968456dc5242ca4abad3946f31555762ee7a3

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:6154387d45e636247202ab86399676e08c614a1c200d2bd13de4c71c91e71956/g' \
    -e '15s/sha256:23baac2ca61d215bbad8a293406a84d708664f1ec67647eac6b19a5d96849700/sha256:c9a89cae9ccc827559741356a63656ff1a450498febb74a40c7b532597604f3f/g' \
    -e '16s/sha256:d1aae7d26399d2a43fb90c9d4a3d0ddab60316a8d9edbe3bcbcf6b0c4e60205a/sha256:d8b4f09ae754c1a86eb126e905c6ac66c1e1e369be9f4425fd2f9fe62b67849d/g' \
    -e '18s/sha256:3019fc5a1384922956da7fa3d1a17221278b44a1a3163af43b294d1bf788ebad/sha256:0de3614b9984a24c028512507b203a8bb1b0227c502125a5f144ec471b806ece/g' \
    -e '37s/sha256:b7ab5d9b49ec58b2fe2d2539787cd5d9b64d2e81177f5936be067621afd448e8/sha256:886c266c44fad04fd0fa77ca74a7b2459162752e65c476128b8117c6993a9022/g' \
    -e '39s/sha256:e081b432feb6abf93b9b25bc3b2518b52a7efc3b9fe0153c28ac0d4e8140a60f/sha256:f20baea7e80557640848968dc657a36a7f04154d38b8a233d29f4ea24e6b3f4a/g' \
    "$wire" > "$work/rebound"
check_false alias thresholds.spec.mkt 's@result.start == 0 && result.end == 0@result.start == 0 \&\& result.end == 1@' 'thresholds::leave#s1.postcondition.2' \
    6154387d45e636247202ab86399676e08c614a1c200d2bd13de4c71c91e71956 020d38b7136f5cbfb6bcac2d09d8ae34377014198f892cb77861e0136421b650

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:318405506a16194e2ef2b720a420d665fa322fc71e64c3f6427ea7644e8d29d2/g' \
    -e '29s/sha256:5d1cce3e81a07a06669c1abdbfc270ef7a892a48f108d4cba994ea31dd0c616c/sha256:2d72119b3148496006f75bb85667342b97adb565b6a75326f946bcf7e43c1a9a/g' \
    -e '30s/sha256:a6d8ff27b5cafa816c84aa72f2f00fbd6bcea74efbedb00be56575c3c6b40ff2/sha256:c26875f66ef177e546da2f5223a3bf404f3a018e1c2a8fcbb87915bcc2dc8502/g' \
    "$wire" > "$work/rebound"
check_false masked thresholds.mkt 's@if n < 24 {@if n < 23 {@' 'thresholds::masked#s6.postcondition.1' \
    318405506a16194e2ef2b720a420d665fa322fc71e64c3f6427ea7644e8d29d2 ab4995084ee9af7e9e45987d349c610694b09a804e63ba2dd953742d5f82a38b

sed \
    -e 's/sha256:9c3efb1334578caab62b855f84377d9a597876543bcde4b5a2ebfa7d06c96587/sha256:35d269f43c13ef61a7f4f56c04b552f99fe098aabb2c8395e63e24eea21a1b28/g' \
    -e '23s/sha256:e50d08db04b506a293266e511fa17e94961fe51c0ae79d123a7bb689c18fae8c/sha256:575f08adf473a7cae7c3908e47eb02257a79ba5133f645e8075afbbfbb7110eb/g' \
    -e '24s/sha256:69dfbdf4adf2ccf91ab7bad24c895c9eb2b3523bfb79915cbf70e1f5f2cd68b0/sha256:f54913b82bd0c4dbaa6d3492de1ee0c59e7510f1b4b56aee49110974599e1f37/g' \
    "$wire" > "$work/rebound"
check_false divide thresholds.mkt 's@data\[1\] / 16;@data[1] / 8;@' 'thresholds::upper#s3.postcondition.1' \
    35d269f43c13ef61a7f4f56c04b552f99fe098aabb2c8395e63e24eea21a1b28 61e7483068a654b7c0f97109131d4df0879c50be8b94ec2ddb9726b497bb1dcd

# Change only definitions, keeping all 47 conclusions and hypotheses
# intact. These diagnostics never provide authority for a build.
"$d" export-model-v1 "$source" "$pin" --ordinary > "$work/original"
tr '\000' '\037' < "$work/original" > "$work/text"
tr '\037' '\000' < "$work/text" | cmp - "$work/original"
definition() {
    sed "$1" "$work/text" > "$work/changed"
    tr '\037' '\000' < "$work/changed" > "$work/changed.bin"
    if cmp -s "$work/original" "$work/changed.bin"; then exit 1; fi
    digest=$(shasum -a 256 < "$work/changed.bin" | cut -c1-64)
    status=0
    "$d" archive-coverage-v222 "$work/changed.bin" "$digest" > "$work/report" || status=$?
    test "$status" = 3
    grep -Fxq "open thresholds::$2" "$work/report"
}

definition 's/| v_Small | v_Medium | v_Large/| v_Small | v_Other | v_Large/' 'band#s5.postcondition.2'
definition 's/| v_Small | v_Medium | v_Large/| v_Small | v_Medium | v_Other/' 'band#s11.postcondition.3'

# Keep the complete obligation lists from all three packages. No package
# may emit code while any of these claims remains open.
retained() {
    module=$kit/libraries/$1
    "$driver" lock "$module" > "$work/root.lock"
    cmp "$work/root.lock" "$kit/locks/$1"
    refuse 3 "$model" "$module" "$pins/$1-v30.pin" --build-checked
    cmp "$pins/$1-v30.open" "$work/err"
    test "$(wc -l < "$work/err")" -eq "$2"
}
retained ciborium 95
retained uuid 44
retained url 81
echo 'Verified 47 claims and rejected eight false sources and two changed declarations. Matched 95 Ciborium, 44 UUID and 81 URL open claims.'
