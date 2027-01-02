#!/bin/sh
# Match the independent 120-statement observer archive. Rebind every
# changed goal and the package hash when testing false propositions.
set -eu
export LC_ALL=C
test "$#" = 4
derive=$1
driver=$2
standard=$3
current=$4
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-bits.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)${case_name:+ in $case_name}" >&2
        cat "$work/err" >&2
        exit 1
    fi
}
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
prepare() {
    "$driver" lock "$pkg" > "$work/lock"
    "$driver" locked "$pkg" "$work/lock" > "$work/input"
    "$driver" source "$pkg" | cmp - "$work/input"
    printf 'makoto-source-payload/2 %s sha256:%s sha256:%s 120\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$(digest < "$work/input")" "$1" > "$work/expected"
}
check() {
    prepare "$1"
    "$derive" source-payload-candidate-v2 "$pkg" > "$work/pin"
    cmp "$work/expected" "$work/pin"
    "$derive" issue-payload-v2 "$pkg" "$work/pin" > "$work/wire"
    test "$(wc -l < "$work/wire")" -eq 120
    for method in 1312 1313 1314 1315; do
        grep -q '"method":'"$method"'}' "$work/wire"
    done
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" > "$work/result"
    grep -Fx '120 declared source payload proofs independently replayed.' "$work/result" > /dev/null
    "$derive" evidence-lock-v1 payload-v2 "$work/pin" | cmp - "$work/lock"
    for mode in build build-checked; do
        "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" "--$mode" > "$work/built.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
        test -s "$work/built.c"
        cmp "$work/locked.c" "$work/built.c"
        "${CC:-cc}" -std=c11 -O0 "$work/built.c" -o "$work/bin"
        "$work/bin" </dev/null
    done
    test "$(grep -c '^m_bool admitted=1;' "$work/built.c")" = 34
    "${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$work/built.c" -o "$work/bin"
    "$work/bin" </dev/null
}
printf 'use std::big_bits::load_le;\nfn main() {}\n' > "$pkg/src/main.mkt"
check 84a0ebdc540b7c05a2c72202fc28a1b2b63e586d328d4520c1a32399c07a2de3
record=$(awk '$1 == "big_bits"' "$(dirname "$0")/maintainer/standard-payloads")
test "$record" = "big_bits load_le $(digest < "$work/wire") $(cat "$work/pin")"
# The original receipt cannot cover the import that now includes to_hex.
(derive=$current/makoto-derive; reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/wire")
sh "$(dirname "$0")/source-module-examples.sh" "$current/makoto-package" "$pkg" "$work" 40
printf 'mod test;\nuse test::load_le;\nfn main() {}\n' > "$pkg/src/main.mkt"
cp "$standard/big_bits.mkt" "$pkg/src/test.mkt"
cp "$standard/big_bits.spec.mkt" "$pkg/src/test.spec.mkt"
sh "$(dirname "$0")/source-module-examples.sh" "$current/makoto-package" "$pkg" "$work" 40

# The observer archive predates to_hex. Mutate the exact implementation
# and companion from the verified import, removing the frame separator.
source=$work/big_bits.mkt
spec=$work/big_bits.spec.mkt
sed '1,/^#file __std_big_bits$/d; /^#spec /,$d' "$work/input" | sed '$d' > "$source"
sed '1,/^#spec __std_big_bits$/d' "$work/input" > "$spec"
cmp "$source" "$(dirname "$0")/source-pinned/standard/big_bits.mkt"
cmp "$spec" "$(dirname "$0")/source-pinned/standard/big_bits.spec.mkt"
cat "$source" > "$pkg/src/test.mkt"
sed '/match result/{s/Some(bytes)/Some(digits)/;s/bytes.len()/digits.len()/;}' "$spec" > "$pkg/src/test.spec.mkt"
check 1f1f02e0539fd9e2952733aee20035f48a7fed1f5747625fc00496aadedd6f90
cat "$spec" > "$pkg/src/test.spec.mkt"
check 2929565607328e943e0ef940ce56b93b19119ecb854f3f9f141439981e07d902

reject 3 source-payload-candidate-v1 "$pkg"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/wire"
for edit in '$d' '1p' 's|selection/2|selection/1|' 's/"method":1312/"method":1313/' \
    's/"method":1313/"method":1314/' 's/"method":1314/"method":1315/' \
    's/"method":1315/"method":1312/' 's/"method":1314/"method":01314/' \
    's/"method":1313/"method":0/' 's/"method":1312/"method":99999/' \
    's/@example3#d.example.2/@example3#d.example.1/'; do
    sed "$edit" "$work/wire" > "$work/bad"
    if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
done
unproved() {
    sed "$1" "$spec" > "$pkg/src/test.spec.mkt"
    if cmp -s "$spec" "$pkg/src/test.spec.mkt"; then exit 1; fi
    prepare "$2"
    failure="test::@example$3#d.example.2"
    reject 3 source-payload-candidate-v2 "$pkg"
    grep -Fx "Cannot establish $failure" "$work/err" >/dev/null
    reject 3 issue-payload-v2 "$pkg" "$work/expected"
    grep -Fx "Cannot establish $failure" "$work/err" >/dev/null
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/wire"
    base=$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
    awk -F'"' -v base="$base" -v failure="$failure" -v prior="test::@example$3#d.example.1" -v goal="$4" -v domain="${5:-}" '
        BEGIN { OFS = FS }
        $12 == failure { $8 = "sha256:" goal; found++ }
        domain != "" && $12 == prior { $8 = "sha256:" domain; revised++ }
        { $4 = "sha256:" base; print }
        END { if (found != 1 || (domain != "" && revised != 1)) exit 1 }
    ' "$work/wire" > "$work/rebound"
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound"
    grep -Fx "Cannot replay $failure" "$work/err" >/dev/null
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound" --build-checked
    grep -Fx "Cannot replay $failure" "$work/err" >/dev/null
}
unproved '/^example to_le_bytes(0, 0) admits/s/admits/forbids/' \
    bc30e44aa22ecb23fb4b36b694e503598d1140370dd3025391e660052a12e3b5 11 \
    3ec7dd81df65219893a872d56bfcd8d039dd704dc6af5d34a01813cc81cb9439
unproved '/^example to_le_bytes(256, 2) forbids/s/forbids/admits/' \
    41a6473cdd069111129bc3390ae2b34a41774ba17812b26b35e42221e32de145 16 \
    1cf325cda5dbba5ca8384611f1f1318d4116c8c6b4a4abf5eb90945a8041846e
unproved '/^example bit_length(1844/s/== 65;/== 0;/' \
    5cf736f0d4f1a999b1049719c52c8f5b1bce581e00a4865032b9db8ec168d861 21 \
    b78a505d1947991e53aca62d51c87c4c8211084c540421f34596a20452c4fac7 \
    120424aa79dc10ef213ffa0732e3fa60ca7e6c5a5504faac8594ace772ec708c
unproved '/^example count_ones(0) ==/s/== 0;/== 1;/' \
    72b6d8e907eb955e559981954f3554999abf6af5039faa1adc9a67c0e29eb8eb 23 \
    1a811e8f5e5fb5f1e1da7a409dbdf5cff193f0dd4e64bdb29beb5c1d84d13450 \
    f81d19fad28a64351462564657519b9052650e8311a7be842d7ea3d8e6259958
unproved '/^example to_binary(11, 3) admits/s/admits/forbids/' \
    5d93c90a061e5c1757d0c20d6438275a79147f2edccc63aec28c6ef59adc175d 33 \
    0a3d8a51d3d1f73192254b4c91575945004755b9f3f0526fdd9233a10eb0eeaf
unproved '/^example to_binary(11, 3) forbids/s/(11, 3)/(11, 4)/' \
    7c687a7d44f57a13555928bf9c03ef37afcee4f4f3196e56f61ad88a43d5f34a 34 \
    5f4b87a40e61d191a7ad878715f144fb74843a9921b8a005d446f8874ecafbc2 \
    1a84645fc323b5539da7d01a0568895fb6a7719c5e6282ec255bd7d5657db695

# A natural beyond the u128 range needs no machine conversion. Typed
# shifts and decimal suffixes preserve the mathematical literals while
# changing the source binding, so evidence from the old source is stale.
variant() {
    sed "$1" "$source" > "$pkg/src/test.mkt"
    sed "$2" "$spec" > "$pkg/src/test.spec.mkt"
    prepare "$3"
    "$derive" source-payload-candidate-v2 "$pkg" > "$work/variant"
    cmp "$work/variant" "$work/expected"
    "$derive" issue-payload-v2 "$pkg" "$work/variant" > "$work/fresh"
    "$derive" source-payload-v2 "$pkg" "$work/variant" "$work/fresh" > "$work/result"
    grep -Fx '120 declared source payload proofs independently replayed.' "$work/result" > /dev/null
    reject 1 source-payload-v2 "$pkg" "$work/variant" "$work/wire"
}
variant '' '/^example count_ones(1844/s/18446744073709551617/340282366920938463463374607431768211457/' \
    ad7c21e5287ee1e77a861f1aaf69ebbabe64cb864fa06a8daadb039793bd6dcc
variant '' '/^example bit_length(1844/s/18446744073709551616/18446744073709551616BigUint/' \
    2929565607328e943e0ef940ce56b93b19119ecb854f3f9f141439981e07d902
variant 's/>> 1;/>> 1u32;/;s/>>= 1;/>>= 1u32;/;s/<< 8)/<< 8u32)/' '' \
    2929565607328e943e0ef940ce56b93b19119ecb854f3f9f141439981e07d902

# Either operand can be a positive mask of the form 2^k - 1. The
# independent statement archive reduces it to a remainder, with the
# right operand taking precedence if both are masks.
variant 's/value \& 1 !=/1BigUint \& value !=/' '' \
    2929565607328e943e0ef940ce56b93b19119ecb854f3f9f141439981e07d902
variant 's/if value \& 1 != 0/let masked = 18446744073709551615 \& value; if value \& 1 != 0/' '' \
    60fe54dc3a6f73d3b03d6555800baf325ea0b3a258f12c4b3f1c8b6d6fe73e40
variant 's/if value \& 1 != 0/let masked = 3BigUint \& 1BigUint; if value \& 1 != 0/' '' \
    cc03ebf09c9cbd2d9675d2f88ec4fda02bfb4932003ccc93806b633d9511faa7
variant 's/value \& 1 !=/value \& 1BigUint !=/' '' \
    2929565607328e943e0ef940ce56b93b19119ecb854f3f9f141439981e07d902
variant 's/if value \& 1 != 0/let masked = value \& 18446744073709551615; if value \& 1 != 0/' '' \
    60fe54dc3a6f73d3b03d6555800baf325ea0b3a258f12c4b3f1c8b6d6fe73e40

variant 's/if value \& 1 != 0/let masked = 340282366920938463463374607431768211455 \& value; if value \& 1 != 0/' '' \
    7f39605ffa88d59951b58f2b85ed1d8cb5e601d99cd295a30557e648c9f9edfe
variant 's/if value \& 1 != 0/let masked = value \& 680564733841876926926749214863536422911; if value \& 1 != 0/' '' \
    fedcab475a852405300cc03983d0cffc1a3930824cdc34841342b407af9c625c

# Require full replay and locked code generation for explicit BigUint
# bindings. The loop measure and the store bound must still hold after
# dropping the unrelated wide remainder hypothesis. Then change one
# source guard or decrement and rebind every affected witness line.
wide_mask() {
    sed "$1" "$source" > "$pkg/src/test.mkt"
    cat "$spec" > "$pkg/src/test.spec.mkt"
    check "$2"
    test "$(grep -c '"method":1326}' "$work/wire")" = 2
    for edit in 's/"method":1326/"method":2/' 's/"method":1315/"method":1326/'; do
        sed "$edit" "$work/wire" > "$work/bad"
        reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
    done
    sed "$3" "$pkg/src/test.mkt" > "$work/changed"
    mv "$work/changed" "$pkg/src/test.mkt"
    prepare "$4"
    failure="test::to_binary#$5"
    reject 3 source-payload-candidate-v2 "$pkg"
    grep -Fx "Cannot establish $failure" "$work/err" > /dev/null
    reject 3 issue-payload-v2 "$pkg" "$work/expected"
    grep -Fx "Cannot establish $failure" "$work/err" > /dev/null
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/wire"
    base=$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
    awk -F'"' -v base="$base" -v measure="$6" -v overflow="$7" -v post="$8" -v bound="$9" '
        BEGIN { OFS = FS }
        $12 == "test::to_binary#s27.termination.1" { $8 = "sha256:" measure; n++ }
        $12 == "test::to_binary#s34.overflow.1" { $8 = "sha256:" overflow; n++ }
        $12 == "test::to_binary#s41.postcondition.1" { $8 = "sha256:" post; n++ }
        $12 == "test::to_binary#s46.bounds.1" { $8 = "sha256:" bound; n++ }
        { $4 = "sha256:" base; print }
        END { if (n != 4) exit 1 }
    ' "$work/wire" > "$work/rebound"
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound"
    grep -Fx "Cannot replay $failure" "$work/err" > /dev/null
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound" --build-checked
    grep -Fx "Cannot replay $failure" "$work/err" > /dev/null
}
wide_mask 's/if value \& 1 != 0/let masked: BigUint = 340282366920938463463374607431768211455 \& value; if value \& 1 != 0/' \
    7f39605ffa88d59951b58f2b85ed1d8cb5e601d99cd295a30557e648c9f9edfe \
    '/^pub fn to_binary/,/^}/s/if i >= out.len()/if i > out.len()/' \
    5244773f4aba89c5ab2697b99b2bbbc7132abaccab8639091c8216c810dce282 s46.bounds.1 \
    967b9a72f45193a82ee1b79a98ea2a897e2044521dd8ee990963a2c9a4af1cfb \
    6100c02e48bd0b633908eb8b4fd6ce792b62a7357aea7ae1bdc6a677df3284ec \
    b9353e1e67ba3a85464b6c7792bb6f4927dc2f460308dd7f4f71eee9e06cc209 \
    21f4184447e0cbbfe231d7bca2ae5eb6ebe43b285b99e7f52d67bcc9bdde20cd
wide_mask 's/if value \& 1 != 0/let masked: BigUint = value \& 680564733841876926926749214863536422911; if value \& 1 != 0/' \
    fedcab475a852405300cc03983d0cffc1a3930824cdc34841342b407af9c625c \
    '/^pub fn to_binary/,/^}/s/i -= 1;/i -= 0;/' \
    e5a43f64371d9f7b4530570235c5ace6df81427157b9b8edd71be662d9683536 s27.termination.1 \
    fc872f3630f194f031274048e6d3051600d53883e642bc1111fbe19cd5ac90cf \
    475b4698b6b7083e023c7add1c0ad498ace7f5cef9d53d3a0973b35434353340 \
    a9eae86958afadc75b06a1c8aa5d570fe15063c8b340e3aaa8aec03161d014a3 \
    5e6c3874b33fe9a2a24609f27d900b793b0a75b742e204b4fe5b20185a428112

refused=0
refuse() {
    case_name=$1
    sed "$2" "$source" > "$pkg/src/test.mkt"
    sed "$3" "$spec" > "$pkg/src/test.spec.mkt"
    if cmp -s "$source" "$pkg/src/test.mkt" && cmp -s "$spec" "$pkg/src/test.spec.mkt"; then
        echo "Unchanged source in $1" >&2
        exit 1
    fi
    reject 1 source-payload-candidate-v2 "$pkg"
    refused=$((refused + 1))
    unset case_name
}
refuse negative '' '/^example bit_length(1844/s/(1844/(-1844/'
refuse signed '' '/^example bit_length(1844/s/51616)/51616BigInt)/'
refuse machine '' '/^example bit_length(1844/s/51616)/51616u64)/'
refuse suffix '' '/^example bit_length(1844/s/51616)/51616BigUintx)/'
refuse leading '' '/^example bit_length(1844/s/1844/01844/'
refuse false_input '' '/^example bit_length(1844/s/(18446744073709551616)/(false)/'
refuse missing_input '' '/^example bit_length(1844/s/(18446744073709551616)/()/'
refuse wrong_bytes '' '/^example load_be(\[255/s/255/256/'
refuse wrong_capacity '' '/^example to_binary(0, 0)/s/Some(\[\])/Some([256])/'
refuse binder '' '/match result/s/text.len()/other.len()/'
refuse construct 's/let mut value: BigUint = 0;/let mut value: BigUint = -1;/' ''
refuse constructor 's/let mut value: BigUint = 0;/let mut value: BigUint = 0BigInt;/' ''
refuse wide_shift 's/<< 8)/<< 64)/' ''
refuse wrong_shift 's/<< 8)/<< 8u64)/' ''
refuse variable_shift 's/<< 8)/<< i)/' ''
refuse wide_assign 's/>>= 8;/>>= 64;/' ''
refuse wrong_assign 's/>>= 8;/>>= 8u8;/' ''
refuse signed_assign 's/>>= 8;/>>= -1;/' ''
refuse shift_limit 's/>>= 8;/>>= 18446744073709551616;/' ''
refuse arithmetic 's/<< 8)/<<% 8)/' ''
refuse wrapping 's/(x-1)/(x-%1)/' ''
refuse max_method 's/usize::MAX -/usize::UNKNOWN -/' ''
refuse bound 's/usize::MAX -/usize::MAX() -/' ''
refuse mask 's/value \& 1 !=/value \& true !=/' ''
refuse mixed 's/as BigUint/as BigInt/' ''
refuse indexing 's/if n == 0/if n[0] == 0/' ''
refuse sequence 's/if n == 0/if n.len() == 0/' ''
test "$refused" = 27
echo "Replayed 120 big_bits proofs on five packages and ten literal variants. Matched ten locked builds and 34 examples per package. Rejected 27 invalid or unsupported sources, edited evidence and eight rebound false propositions."
