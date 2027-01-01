#!/bin/sh
# Quantified frames, word limits and projected record fields.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-borders.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v33
issue=issue-model-selections-v33
check=source-model-selections-v33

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
    refuse 3 source-model-candidate-v32 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v33 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/33","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v32 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build


    for method in 839 840 841 842 843 844 845 846 847 848 849 850 967 968; do
        sed '1s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/borders" borders 59 'borders::extend#s0.overflow.1' \
    21f3a4505350d3cc427459db2558d8afd81ec45f01dfa72ed10cdc16cd96a3f3

# Check the upper endpoint selected by the producer. The other claims
# also admit older proofs, so check the new methods directly as well.
sed -n '12p' "$wire" | grep -q '"method":842}$'
sed -e '6s/"method":[0-9]*}/"method":840}/' \
    -e '7s/"method":[0-9]*}/"method":841}/' \
    -e '8s/"method":[0-9]*}/"method":842}/' \
    -e '10s/"method":[0-9]*}/"method":843}/' \
    -e '11s/"method":[0-9]*}/"method":847}/' \
    -e '14s/"method":[0-9]*}/"method":844}/' \
    -e '16s/"method":[0-9]*}/"method":845}/' \
    -e '17s/"method":[0-9]*}/"method":846}/' "$wire" > "$work/explicit"
wire=$work/explicit
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '59 declared library source proofs independently replayed.' "$work/replayed"
sed -e '10s/843}$/849}/' -e '14s/844}$/848}/' "$wire" > "$work/shared"
grep -q '"method":849}$' "$work/shared"
grep -q '"method":848}$' "$work/shared"
"$d" "$check" "$source" "$pin" "$work/shared" > "$work/replayed"
grep -Fxq '59 declared library source proofs independently replayed.' "$work/replayed"
for edit in '6s/840}$/841}/' '7s/841}$/840}/' '8s/842}$/844}/' '10s/843}$/842}/' \
    '11s/847}$/844}/' '14s/844}$/849}/' '16s/845}$/848}/' '17s/846}$/845}/'; do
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
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:50d3be375c26e8c51a4495bd63dcd48150e3266dbc7c1a29f30e0aa8cf87bbc1/g' \
    -e '6s/sha256:4ae306f15a81d97c7ed7c72dcf0ef0360fbe57dbdb31fc1e1fa8e7d1b213f713/sha256:f3327012fcf91e96ffc06d2c3a565905dcc137c65ae5b78e18d87fa4e5249cb4/g' \
    -e '7s/sha256:47f4e6712de19c1fb52776eae24ba9fb821a13a8371a05dc1b86540580e14a24/sha256:12a6eb413b51162f5c27acf0f3ba0cfe30979b7db06bd3e2054e4a06024e6ee1/g' \
    "$wire" > "$work/rebound"
check_false frame borders.mkt 's@ok: true, end: n@ok: true, end: 0@' 'borders::clear#s2.postcondition.1' \
    50d3be375c26e8c51a4495bd63dcd48150e3266dbc7c1a29f30e0aa8cf87bbc1 f1a5ddc030edeea84763247c7d408ab03d0c293a54903aecd56fa671ff18c8f0

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:0a2437efa0752fa8d911e5471d6f21fc90d0413867b2b4850e8aca70520364cf/g' \
    -e '6s/sha256:4ae306f15a81d97c7ed7c72dcf0ef0360fbe57dbdb31fc1e1fa8e7d1b213f713/sha256:096e87be838ca4da6d8b4ac43725184f8a9114de65f06c04749230e42c9a2ca3/g' \
    -e '7s/sha256:47f4e6712de19c1fb52776eae24ba9fb821a13a8371a05dc1b86540580e14a24/sha256:ba9f09e8b4b47667a4076f81c3af0463ea8e8cad197ead328267097f1d50e7ad/g' \
    "$wire" > "$work/rebound"
check_false guard borders.mkt 's@ok: true, end: n@ok: false, end: n@' 'borders::clear#s2.postcondition.2' \
    0a2437efa0752fa8d911e5471d6f21fc90d0413867b2b4850e8aca70520364cf 1cb6f9b0e413042be3aa3be1fd9de5d48c16e9bac745ac5812a40dce2e51538e

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:ef186e69b8f422d6c4ef5aae074dd50e31e94a6dfd828ca26d159b5c74791563/g' \
    -e '8s/sha256:b90d5be9fa9840f013f24f630caa7fff1e6479409114c8fc0bb3d1cea9dd36c7/sha256:82cb74b38fded644129fb1c294e0028a816355ece823b273ecf09e0549f5bf4a/g' \
    -e '9s/sha256:b27ae1e712f4ad5523e1f398671352f56342cdd1eea2905584e4f607ef3158b6/sha256:0b428bc5d983dda12322031180ec2b7750ee2a85fc38864820de2b17856e174c/g' \
    -e '29s/sha256:af45c30c93565b407b1ddb9e217b51fec3bc9f80837ec96ccba42b6aec08e82d/sha256:c7096779a4afa9fa6169fb8dd9c8f08b342e289d96185fe8f3f65418adcd3e65/g' \
    -e '32s/sha256:69dfc8b034a9fd7be36872aca18d8ad0f7bba8d1a2168254e7c6be83b2205545/sha256:3370516970dbf2f51350207120e22859f2bab9573dff469ced93043cd107b09e/g' \
    "$wire" > "$work/rebound"
check_false total borders.spec.mkt 's@n <= budget - m@n >= budget - m@' 'borders::total#s0.overflow.1' \
    ef186e69b8f422d6c4ef5aae074dd50e31e94a6dfd828ca26d159b5c74791563 1584c97a1fc276f7e62ddfeb003b9af4103d0ad3fc3060712a9248d7cea0634d

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:1dc98823422a71ed54131ea355d817b91a75b506ec55acf836459d3a70bb9a96/g' \
    -e '10s/sha256:ac616e8e1541654a2db9d0e00d82ba85b00726246c55bde2d0f624b4677b75a2/sha256:f68a826b9468dcb04983e1eeda52f8d0572d7ebe917b0fb73069f67ba7d543d4/g' \
    -e '11s/sha256:0e3c2def25c68f3b65cc3c5cde1cc132b2c534f1521d3ca5f43faff5eb47bdcd/sha256:a7658a25b4b19443d0c2d868c7763c84f49fe5a4b627b254c24c5884af0d9db2/g' \
    "$wire" > "$work/rebound"
check_false growth borders.mkt 's@return r\.start + n;@return r.cap + n;@' 'borders::grow#s1.overflow.1' \
    1dc98823422a71ed54131ea355d817b91a75b506ec55acf836459d3a70bb9a96 5f4d5acd3734e2c27120a8998652ee3e4530509d55649e08a6d31772547b3db9

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:94d17d034b8077c7b1f19b2a4939af56058fb65ba43445fdb99936b7d27e5df6/g' \
    -e '12s/sha256:304052b92ad440f65f5fc493849b33c7e3e8a6e3f9701807d659b29cf4673d92/sha256:6d3f22660c5dd2300b37ad03147a06a022c8f8c78253feae8c8bbe9317e0bd85/g' \
    -e '13s/sha256:4c8c63e13bb3a672c980b27ec070c0b27bcf72eff024026f7cec98d385c88e71/sha256:524a413bc06ae22ba98b1f4371a3a51cb141e4378031f751bba3896357987ad4/g' \
    -e '43s/sha256:800d0c4eeac3c0dc82fe998e4c393e67adef54dae709930127ce0973a10aeba9/sha256:fa0cf044524d28cb63486a2ccd10af5f85af1289ca3781a80ad56c5747fec910/g' \
    -e '46s/sha256:3a06c4de5732b94e10dfdd65a2043510aff8775f6e195bc9994e894daa5228f9/sha256:181c648020d9ab4456ff1c41df85df69247cf0cb1a9a60ea64ce871f59c72180/g' \
    "$wire" > "$work/rebound"
check_false extension borders.spec.mkt 's@n <= 3 \* (i - s)@n >= 3 * (i - s)@' 'borders::extend#s0.overflow.1' \
    94d17d034b8077c7b1f19b2a4939af56058fb65ba43445fdb99936b7d27e5df6 b3bcfb6d54f47db0c4a13183b729cd6ac3ea23f0014c6afee169eee2217c3790

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:cbcf75d32f17c988766e2a0fa1ab8031962ed5f4179e5c2e6d4460c2f84fc588/g' \
    -e '14s/sha256:1e20d4147597c437d42787d6b990e4df71b4050c30698b0b5fa679f5cabc45a0/sha256:00bb557d74eb177c34e64df3ee55821711cd55c867cba1caddea3b0a10ec1dc7/g' \
    "$wire" > "$work/rebound"
check_false literal borders.mkt 's@return Step { n: 1 };@return Step { n: 0 };@' 'borders::one#s1.postcondition.1' \
    cbcf75d32f17c988766e2a0fa1ab8031962ed5f4179e5c2e6d4460c2f84fc588 ec8f16f64eebea43ff9730ad3fe34ba41651115240becc83bef009b4740ff173

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:5f03b753bc49c09c9e370ede355323c4ac2e802d29cd2a3e8b837ec1e472aeac/g' \
    -e '14s/sha256:1e20d4147597c437d42787d6b990e4df71b4050c30698b0b5fa679f5cabc45a0/sha256:ea0e1afe12c1bdd8bacd70c0f165dbb242606d17aa09d1a43370e9a6d2c384a4/g' \
    -e '16s/sha256:1906a4beae3334062b7d48166ae9f56bab831a9c4eddefe5fe5fae227b59389d/sha256:0c816479780ae9e8f323e0ecb6d5c40bf1ed3da3b687e86e6048cebe33fac95b/g' \
    -e '17s/sha256:dcc8e4ad7432c12fda94f31c8680a2e5e1012842b1057f6acc58788286857f70/sha256:41daa213e86bf736ee6b2770a336d397dc88408216f00408dabde5f49805c1eb/g' \
    -e '50s/sha256:e83b7b7439eb4cd4959762d3e6234881694d5bfe6a23212aa1cc11e736a4a960/sha256:556e23f18d2408134c932050e295fcd6d58a47ea7ef3665fb259efa6fb611558/g' \
    -e '53s/sha256:d832cc5376cac1d3cc65b9beba1eeca8537afb2445de365e4ce24741acb3f9ad/sha256:acf4de77002f69646c2bdae5186794a6bd0c40359ce8cdbca245d814d1a0a0e2/g' \
    "$wire" > "$work/rebound"
check_false capacity borders.spec.mkt 's@result\.n <= m - i@result.n <= m@' 'borders::advance#s3.overflow.1' \
    5f03b753bc49c09c9e370ede355323c4ac2e802d29cd2a3e8b837ec1e472aeac 3fa43ca158482dbf69306eb687f6deba1cd308c2899f960a1c73c4162d83160a

sed \
    -e 's/sha256:01567201bcd6be26ebcf97e9f58fe3c700fc4c6f6b122988366115c3d927f278/sha256:0b7ac24f9f9fca926b68ba2d2b7e51a60aeec0842df0705dcf5819ce1a2fba8d/g' \
    -e '17s/sha256:dcc8e4ad7432c12fda94f31c8680a2e5e1012842b1057f6acc58788286857f70/sha256:d59b71cd562c40d75d440f1f8d1e6c5ce09f740c5cf5051fbcfd90a4d44671b0/g' \
    -e '56s/sha256:8e5336d57dc7db2fb24dd5481cea933755e1664d6f8c18f841106c9ab1792219/sha256:f735acf173a351719ca86d4e09effdefc5ffe5f81034935eeabc31d311c97a34/g' \
    -e '59s/sha256:fec44865ca4010b14b12d0c7f6966116a89c2ab20442f6099a9de680d7f0e36f/sha256:3e7a682a3a2d6dabb531f73d23f4a521e3683be7cb2ebc5cded923c805a7b431/g' \
    "$wire" > "$work/rebound"
check_false edge borders.spec.mkt 's@ensures result <= m;@ensures result < m;@' 'borders::advance#s4.postcondition.1' \
    0b7ac24f9f9fca926b68ba2d2b7e51a60aeec0842df0705dcf5819ce1a2fba8d 0ef67b08c6d0cdb02ca629d4db4fddb2fe7bf32f1ea6183f8433deeabcfa974a

# Change only definitions, keeping all 59 conclusions and hypotheses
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
    "$d" archive-coverage-v228 "$work/changed.bin" "$digest" > "$work/report" || status=$?
    test "$status" = 3
    grep -Fxq "open borders::$2" "$work/report"
}
definition 's/x0_r.f_start ≤ x0_r.f_end/x0_r.f_start ≥ x0_r.f_end/' 'grow#s1.overflow.1'
definition 's/(x0_r.f_start ≤ x0_r.f_end) ∧ (x0_r.f_end ≤ x0_r.f_cap)/(x0_r.f_start ≤ x0_r.f_end) ∨ (x0_r.f_end ≤ x0_r.f_cap)/' 'grow#s1.overflow.1'

# Keep the complete obligation lists from all three packages. No package
# may emit code while any of these claims remains open.
retained() {
    module=$kit/libraries/$1
    "$driver" lock "$module" > "$work/root.lock"
    cmp "$work/root.lock" "$kit/locks/$1"
    refuse 3 "$model" "$module" "$pins/$1-v33.pin" --build-checked
    cmp "$pins/$1-v33.open" "$work/err"
    test "$(wc -l < "$work/err")" -eq "$2"
}
retained ciborium 55
retained uuid 42
retained url 10
echo 'Verified 59 claims and rejected eight false sources and two changed declarations. Matched 55 Ciborium, 42 UUID and 10 URL open claims.'
