#!/bin/sh
# Result discriminants and payload projections with checked declarations.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-outcomes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v28
issue=issue-model-selections-v28
check=source-model-selections-v28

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
    refuse 3 source-model-candidate-v27 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v28 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/28","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v27 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build

    for method in 439 499 767 769 771 772 967 968; do
        sed '1s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/outcomes" outcomes 12 'outcomes::read#s2.postcondition.1' \
    3220cd5c3fdbd6141857f99f1a6cea8b3ade1a8c58e299c72d5843953b1d5392

# Each exact method below was derived separately from the current
# issuer. Check the order and identity of all twelve selections.
sed -n 's/.*"method":\([0-9]*\)}$/\1/p' "$wire" > "$work/methods"
printf '%s\n' 768 768 771 768 769 769 770 769 770 770 769 769 | cmp - "$work/methods"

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
    -e 's/sha256:6edf96a142cb52fe332a69ef3aab0beff0f8427126ca4af58ce3add812a50fd3/sha256:df07bfaead8457dc9b2db252091b3f31520948e8678d6f23f84fda78d1b23107/g' \
    -e '1s/sha256:fd18c7d554770d4459690b788a53d0285658d309158d7861770e14a474ae0e15/sha256:7d3abb537ac9f6f9c322af889021e7ff78edd3af8497e9da28668fa6a9192407/g' \
    -e '6s/sha256:84d8b31de114b9c403f5e9e9d3391f8897dc6708355d1ee78eaae2bcd4a08015/sha256:ecf639d00a7da522ce2132a0c0aefe332c217cd8f1b0f2961486fb4353b43b3b/g' \
    -e '8s/sha256:b0e52ef34d5b5449cd3447a63f88bcb4651df549c0584834406d906127804b1c/sha256:4e0f0c1366485d4d94453e64d3d7fa8d18ddb45fa3aadbdd01b44fb14e297921/g' \
    "$wire" > "$work/rebound"
check_false inactive outcomes.spec.mkt 's/Err(_) => true,/Err(_) => false,/' 'outcomes::read#s2.postcondition.1' \
    df07bfaead8457dc9b2db252091b3f31520948e8678d6f23f84fda78d1b23107 5487e0a1f700584050ad8c017cca13f208e97d33d0d136b54736f4b33ea518c6

sed \
    -e 's/sha256:6edf96a142cb52fe332a69ef3aab0beff0f8427126ca4af58ce3add812a50fd3/sha256:d526ebc54e0e7a9c60228b0a607bde4c2b472858066f97bd0ab42e705b565da6/g' \
    -e '2s/sha256:b19d774a3a54bbcc9ee75741d42ea4a59171f91811d1a6b1562d316b1eba7ed5/sha256:bd545064a0a7bed4ef6acd2e8fb7004b0e88f02e70226716c7aa53e1276b75c1/g' \
    -e '6s/sha256:84d8b31de114b9c403f5e9e9d3391f8897dc6708355d1ee78eaae2bcd4a08015/sha256:5d12cabae8a850662b39eb93c7f784d04ef746110ab07dafe20e0e382b48ef04/g' \
    -e '8s/sha256:b0e52ef34d5b5449cd3447a63f88bcb4651df549c0584834406d906127804b1c/sha256:91344d79cb3e7df033c313bd15e38675aaac699e7c6a9c9b8592b0306cd394b7/g' \
    "$wire" > "$work/rebound"
check_false success outcomes.spec.mkt 's/ensures is_err(result);/ensures is_ok(result);/' 'outcomes::read#s2.postcondition.2' \
    d526ebc54e0e7a9c60228b0a607bde4c2b472858066f97bd0ab42e705b565da6 f8e3aaf274972f063889c9b15e9965ddeba6844c72b2fd2cbd15749b0cfc24ff

sed \
    -e 's/sha256:6edf96a142cb52fe332a69ef3aab0beff0f8427126ca4af58ce3add812a50fd3/sha256:7bbd5db1b91e82bfffb8f4cee29192e69bfbf567ead9511c7e1ad751eb854fb9/g' \
    -e '3s/sha256:57923f9c08740b59901c3f6d598e7388d8f7d52ea61e6cad17fdcd4eaeb43a48/sha256:991b65ce8fbfd3270cb2e3c4082acfc7e0b9e15e25478443c2a3834ee224fc2e/g' \
    -e '4s/sha256:976e9f34d454f70eae2f5082809004f25fbb3266451b7d8264bd264081a65b15/sha256:75afc706dee395fef36f20ce9ebf8b3d629d38b798883d84ae6848c27316cd69/g' \
    "$wire" > "$work/rebound"
check_false field outcomes.mkt 's/code: 7/code: 6/' 'outcomes::stamp#s3.postcondition.1' \
    7bbd5db1b91e82bfffb8f4cee29192e69bfbf567ead9511c7e1ad751eb854fb9 cbba36df0481ff0a6e438d91a4191e838008a67a8dcbb7fe6a5a8a54f95f68d5

sed \
    -e 's/sha256:6edf96a142cb52fe332a69ef3aab0beff0f8427126ca4af58ce3add812a50fd3/sha256:994a20a44057adea085d7f1cd5d306631ad1ad114c1b309d631721d3640700ad/g' \
    -e '6s/sha256:84d8b31de114b9c403f5e9e9d3391f8897dc6708355d1ee78eaae2bcd4a08015/sha256:aa0bf1e144b35a1011e5dc624a465572f96c8537cae27475adf88e5c8da432b3/g' \
    "$wire" > "$work/rebound"
check_false empty outcomes.spec.mkt 's/example read(\[\]) ==/example read([]) !=/' 'outcomes::@example1#d.example.2' \
    994a20a44057adea085d7f1cd5d306631ad1ad114c1b309d631721d3640700ad 38c5b664d9da1326a56a414edb4cd509129821968678f32e8b1e453ae07501df

sed \
    -e 's/sha256:6edf96a142cb52fe332a69ef3aab0beff0f8427126ca4af58ce3add812a50fd3/sha256:db956de52b229b0585cfbd676903a68cc17aa57d60cd5b9fd1e9b74c19b3a303/g' \
    -e '9s/sha256:a3f33d321caa23638a1f829dbde8971daebc98a4b8e03857e8c7df90a2f48769/sha256:41a0100ab28eec5a4709c98e5dc3af951e6ea2b1b5d0f3dbdb5401af1c8cc0d8/g' \
    -e '10s/sha256:37cf285a1a5876cf6075b8648a762a82e679ea193a122df47bb749fa314a3b57/sha256:3a8082f3fecd2887b5e50b5a4789aa4fdd1be27aa0c5c4257768b1b48fcd5894/g' \
    "$wire" > "$work/rebound"
check_false wrongsize outcomes.spec.mkt 's/code: 7, size: 2/code: 7, size: 3/' 'outcomes::@example3#d.example.2' \
    db956de52b229b0585cfbd676903a68cc17aa57d60cd5b9fd1e9b74c19b3a303 20769719b94169776ad3634e544742272351c589772f8c32f62db05ce96d81cb

sed \
    -e 's/sha256:6edf96a142cb52fe332a69ef3aab0beff0f8427126ca4af58ce3add812a50fd3/sha256:a51cd1c602ab3d93cca09edcf2c161e90e336e256fc8688bfdbc62c43ad56f95/g' \
    -e '12s/sha256:be66a6bbe8f386160da6e3da2fba25d19da6ab6678750499c71adda00d5d3e12/sha256:8fdaa55a00b58d311a86acafc8e576ba37e8dd80551b517fb58ce0a5a3180d8c/g' \
    "$wire" > "$work/rebound"
check_false error outcomes.spec.mkt 's/stamp(\[4, 9\]) != Err/stamp([4, 9]) == Err/' 'outcomes::@example4#d.example.2' \
    a51cd1c602ab3d93cca09edcf2c161e90e336e256fc8688bfdbc62c43ad56f95 e61b856daf76ea959765c624b27ba4c0c5419b2b0eab5541a6d329326c416202

# Change only definitions, keeping all twelve conclusions and hypotheses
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
    "$d" archive-coverage-v218 "$work/changed.bin" "$digest" > "$work/report" || status=$?
    test "$status" = 3
    grep -Fxq "open outcomes::$2" "$work/report"
}
definition 's/| \.v_Err _ => (1 : Int)/| .v_Err _ => (0 : Int)/' 'read#s2.postcondition.2'
definition 's/| \.v_Ok _ => (0 : Int)/| .v_Ok _ => (1 : Int)/' 'stamp#s3.postcondition.2'
definition 's/| \.v_Ok p0 => p0/| .v_Ok p0 => ({ f_code := (0 : Int), f_size := (0 : Int) } : MakotoPkg.m_outcomes.T_Stamp)/' 'stamp#s3.postcondition.1'

# Keep the complete obligation lists from both packages. Neither package
# may emit code while any of these claims remains open.
retained() {
    module=$kit/libraries/$1
    "$driver" lock "$module" > "$work/root.lock"
    cmp "$work/root.lock" "$kit/locks/$1"
    refuse 3 "$model" "$module" "$pins/$1-v28.pin" --build-checked
    cmp "$pins/$1-v28.open" "$work/err"
    test "$(wc -l < "$work/err")" -eq "$2"
}
retained ciborium 101
retained uuid 61
echo 'Verified twelve claims, refused six changed sources and three changed definitions, and matched 101 Ciborium and 61 UUID open claims.'
