#!/bin/sh
# Ordered record fields, guarded payloads and signed reflection.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-intervals.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v32
issue=issue-model-selections-v32
check=source-model-selections-v32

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
    refuse 3 source-model-candidate-v31 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v32 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/32","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v31 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build


    for method in 809 811 812 813 814 815 967 968; do
        sed '1s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/intervals" intervals 22 'intervals::measure#s5.overflow.1' \
    874f023021b93d65fbe44a5601219d5853441b757cffe1312cac8075a48ceef9

# Exercise the five added methods explicitly. Other methods can prove
# the width claims under the same ordered-interval precondition.
sed -e '1,2s/"method":[0-9]*}/"method":810}/' "$wire" > "$work/explicit"
wire=$work/explicit
sed -n -e '1,5p' -e '8p' "$wire" | sed -n 's/.*"method":\([0-9]*\)}$/\1/p' > "$work/methods"
printf '%s\n' 810 810 811 812 814 813 | cmp - "$work/methods"
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '22 declared library source proofs independently replayed.' "$work/replayed"
for edit in '1s/810}$/811}/' '3s/811}$/812}/' '4s/812}$/811}/' '5s/814}$/813}/' '8s/813}$/814}/'; do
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
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:7f05e20c5844872bca0102d93d9e175d6c1f796f947e11569635796d71c3a49d/g' \
    -e '1s/sha256:79c3faeea08848ac192ed02a873cb946ef19d28a19365881de6d54643e45e114/sha256:42ba9f579f615dab0687e6842f0e2642650350405c855222133edd69319b3cbb/g' \
    -e '2s/sha256:9bf0568f2ebbfcf24471891291981f411add4e31771466ac3e24ed0307ee82c2/sha256:27c81e9e69bf8486504ca04369ae8a73bc2293dba1c43c67e650701970b6fc5f/g' \
    "$wire" > "$work/rebound"
check_false width intervals.mkt 's@return r.hi - r.lo;@return r.lo - r.hi;@' 'intervals::width#s2.overflow.1' \
    7f05e20c5844872bca0102d93d9e175d6c1f796f947e11569635796d71c3a49d a21d70fbfec8ba5a083e98cbd5691077f2920f69aa59917bac74954dffabdb9f

sed \
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:8c5ce51a752a2f92ae41522312888063f2f328ae1f93bf13f73aed9e6463d414/g' \
    -e '1s/sha256:79c3faeea08848ac192ed02a873cb946ef19d28a19365881de6d54643e45e114/sha256:3787f98e284e214aad63e7b3ccb8c3d892a9060a51f0d80d8bfb6100f83e97b8/g' \
    -e '2s/sha256:9bf0568f2ebbfcf24471891291981f411add4e31771466ac3e24ed0307ee82c2/sha256:22474984e340df15a4a9b306513e7408f7691398a0d2839ab2892b21bf379dc1/g' \
    -e '10s/sha256:0e6ec936d6238358be3f13cea6418e3f9a6b5db2907c0c9d136dbe0324e1e95b/sha256:3c1f92f245c577641314139110fa4bcd5a80f6d26afd0a16c5b3c8fb471e3a7b/g' \
    -e '13s/sha256:3d36e66dda02732ad33b2abc20805596cdce7de051ac442ed2ee98ec6299be05/sha256:cfd4c7fb77c69b319a25546e3e83254502f7d1e302e724721f3febfa992d616e/g' \
    "$wire" > "$work/rebound"
check_false ordering intervals.spec.mkt 's@requires ordered(r)@requires !ordered(r)@' 'intervals::width#s2.overflow.1' \
    8c5ce51a752a2f92ae41522312888063f2f328ae1f93bf13f73aed9e6463d414 e0329dc2ac201c98dd4563d5aecd5a539070c1b86e8f970cfd1052e41ba3c493

sed \
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:5ea47b5fb51a4de3db2ad5e152afc44d6937bf27d7fe4673faa54bb5c48e5da1/g' \
    -e '3s/sha256:72761f0ba4687d400a0264ddf5194307a82de671b29ad81c0391efe1f56f8765/sha256:b1faaefb175ccd109a73e7e97d97d145cad0ab3a4657feb008491cb2625ffcb3/g' \
    -e '4s/sha256:1b7b98cf2a24b0d8e7d293484cbd15c454831d00fe2224d59643062376ce3a9d/sha256:abdd73576e683c827608ce0ac2f9a2ac9b467fb702d50b4aac36687e7de5350b/g' \
    -e '7s/sha256:487d5d62e53a02ff2c6a570ae410dbc516ba12404f653f529f5706652d75f0f3/sha256:05fa149b0a6a5d1a4935c2fe7cc5dd2ecfeae470052008125be2d46b3b7b40a2/g' \
    -e '8s/sha256:015212ab65c715211c552bb15615058be83aadb25bbaee09abaa55117394b501/sha256:a1f777ff4a6ebac80e0167c3df745eeea2ffc99613c1e66a9a2ddc56788873ca/g' \
    "$wire" > "$work/rebound"
check_false guard intervals.mkt 's@r.lo <= r.hi && r.hi <=@r.lo >= r.hi \&\& r.hi <=@' 'intervals::measure#s5.overflow.1' \
    5ea47b5fb51a4de3db2ad5e152afc44d6937bf27d7fe4673faa54bb5c48e5da1 96f9d4711faf7ec527d2db39d8ca3924655a77ea1d8d730dc1cbcb07a379737d

sed \
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:57602c68ec2081335766937bb74b4198dd41030121bd320cc4cd438ad4856236/g' \
    -e '3s/sha256:72761f0ba4687d400a0264ddf5194307a82de671b29ad81c0391efe1f56f8765/sha256:43245709a44fae9d2de714b023c9ae043ddc6bbf2577bcb34a4d8199aae1058b/g' \
    -e '4s/sha256:1b7b98cf2a24b0d8e7d293484cbd15c454831d00fe2224d59643062376ce3a9d/sha256:a51d49657b42903b0231d1a7de1e9c2248df52a8150a6a2235692390531d0f2b/g' \
    "$wire" > "$work/rebound"
check_false span intervals.mkt 's@let width = r.hi - r.lo;@let width = r.lo - r.hi;@' 'intervals::measure#s5.overflow.1' \
    57602c68ec2081335766937bb74b4198dd41030121bd320cc4cd438ad4856236 f16f7e70cb32a27b5e56a222630fa54d802a493c1f0c085cb085b27380d2efd1

sed \
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:66bfd8cedf2bc9c90dfde1416dcefa6263e77c1fa732759f97d9c44dd0ea986c/g' \
    -e '4s/sha256:1b7b98cf2a24b0d8e7d293484cbd15c454831d00fe2224d59643062376ce3a9d/sha256:3a5db4a78d847ca5c5046ddc1112eb1e1ee879302ea07654fb16d8dd095200be/g' \
    -e '16s/sha256:aceacdf07bcc57112da3ea6db0f0cd591a153db5f98faf79606cffd641f529ec/sha256:c7184ffc9709bda50327dfd97ef4b9abbd30d0dabee95484e27797bcd1b76ed0/g' \
    -e '18s/sha256:59f8f11def0d76661f7e2075e3376acc51c37f382217d24594eb8c732faefe17/sha256:c8ce0cfa6db7ba4c023458edc12459f51917bf10f97e46031be5aef1915875da/g' \
    "$wire" > "$work/rebound"
check_false empty intervals.spec.mkt 's@ensures result <= data.len();@ensures result < data.len();@' 'intervals::measure#s8.postcondition.1' \
    66bfd8cedf2bc9c90dfde1416dcefa6263e77c1fa732759f97d9c44dd0ea986c c352d7cb7a92998496f6bee5145d848ed33ff74d2bd9f5c87a5d371ed12a0c66

sed \
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:13659efb72f95e8b6412b1a38629bb9bfd00672bfb2d3701bbd38f90a67aa883/g' \
    -e '8s/sha256:015212ab65c715211c552bb15615058be83aadb25bbaee09abaa55117394b501/sha256:07463b492c4ea66589ac50df8cecef958c6de796de38990bc6a4a81c4233e720/g' \
    "$wire" > "$work/rebound"
check_false begin intervals.mkt 's@lo: 0, hi: data.len()@lo: 2, hi: data.len()@' 'intervals::read#s10.postcondition.1' \
    13659efb72f95e8b6412b1a38629bb9bfd00672bfb2d3701bbd38f90a67aa883 b7a46c54bc386e812eb607e04ec557d1529cedee42469f6ebc3e81f7b79771d7

sed \
    -e 's/sha256:1a0923e7044b3fdceb27ec88ed5b4368e04a0c57503c690f9243f057056a1658/sha256:a4f008ff984e54d0620b95974e65854909eb9cc71e8aa78eb7fd0e3688bd2d4c/g' \
    -e '5s/sha256:253caf469e15b91c887e618ec5f5264ac8426b6314804dc23ade6e6cdb65be16/sha256:040f60539f3dec030708a20ada9891f77ab97738a1c59098446080cf7e3eaa75/g' \
    -e '6s/sha256:07c19261115148bd7bf699eaf859704f8960bda069efe36b2892ecf37a4a0e5b/sha256:93e1dc7dde720ea9d4dfa1b06c0c8d5cea248be77a25902287adafad9d8b42b9/g' \
    "$wire" > "$work/rebound"
check_false negative intervals.mkt 's@return -1 - v;@return -2 - v;@' 'intervals::mirror#s0.overflow.1' \
    a4f008ff984e54d0620b95974e65854909eb9cc71e8aa78eb7fd0e3688bd2d4c 0caa291d34da6d510b4462c13c19bf06433caa5da8acc75d0d3c6773f29be27e

# Change only definitions, keeping all 22 conclusions and hypotheses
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
    "$d" archive-coverage-v226 "$work/changed.bin" "$digest" > "$work/report" || status=$?
    test "$status" = 3
    grep -Fxq "open intervals::$2" "$work/report"
}
definition 's/x0_r.f_lo < x0_r.f_hi/x0_r.f_lo > x0_r.f_hi/' 'width#s2.overflow.1'
definition 's/| \.v_Ok p0 => p0/| .v_Ok p0 => ({ f_lo := (0 : Int), f_hi := (1 : Int), f_cap := (1 : Int) } : MakotoPkg.m_intervals.T_Range)/' 'read#s10.postcondition.1'
definition 's/| \.v_Ok _ => (0 : Int)/| .v_Ok _ => (1 : Int)/' 'read#s10.postcondition.1'

# Keep the complete obligation lists from all three packages. No package
# may emit code while any of these claims remains open.
retained() {
    module=$kit/libraries/$1
    "$driver" lock "$module" > "$work/root.lock"
    cmp "$work/root.lock" "$kit/locks/$1"
    refuse 3 "$model" "$module" "$pins/$1-v32.pin" --build-checked
    cmp "$pins/$1-v32.open" "$work/err"
    test "$(wc -l < "$work/err")" -eq "$2"
}
retained ciborium 55
retained uuid 43
retained url 65
echo 'Verified 22 claims and rejected seven false sources and three changed declarations. Matched 55 Ciborium, 43 UUID and 65 URL open claims.'
