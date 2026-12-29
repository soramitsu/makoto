#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v31.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v31
source=source-archive-v31
lock=$work/lock
pin=$work/pin
check() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then
        cat "$work/out" "$work/err" >&2
        echo "Expected $expected, got $rc for $*" >&2
        exit 1
    fi
    if [ "$rc" = 1 ] || [ "$rc" = 2 ] || { [ "$rc" = 3 ] && [ "$1" = "$candidate" ]; }; then
        test ! -s "$work/out"
    fi
}
reference() {
    printf 'makoto-source-archive/31 archive-coverage-v199 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
accepted() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q "^total $1 .* open 0$" "$work/out"
}
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
pkg=$work/examples
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "local_examples"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8
    requires x <= 254
    ensures result == x + 1;
example bumped(3) == 4;
example bumped(4) != 4;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8 {
    x + 1
}

fn prior(x: u8) -> u8
    requires x > 0
    ensures result == x - 1
{
    x - 1
}

example prior(3) == 2;
example prior(4) != 4;
SOURCE
body=$pkg/src/sample.mkt
spec=$pkg/src/sample.spec.mkt
cp "$body" "$work/local"
cp "$spec" "$work/public"
reference 768376bdf612aa6cd68d4acceadb602d43cd0f277c4002c241d8d2fe76070c0b \
    5942fc9958a037fae22046ca0a149a3d4c10747e1f9dd674382cb79ed3ce8e5c 16
accepted 16
check 1 source-archive-candidate-v30 "$pkg" "$lock"
check 1 "$source" "$pkg" "$lock"
sed 's/prior(4) != 4/prior(4) == 4/' "$work/local" > "$body"
check 1 "$source" "$pkg" "$pin"
reference 134aee859a73682c3b30dd31caa612350bb34a55f538111392e2a3b5b1a32c52 \
    b8ab4c3b075a1ce9df169010974fa903d30a1d1fd631656c1b4e1d7f744de19b 16
incomplete 'sample::@example4#d.example.3' 16
sed 's/prior(3) == 2/prior(0) == 2/' "$work/local" > "$body"
reference 9559eb2bc4b9da8fe2f74780ce82f345181b4b125990f1de66bcc2e18a789fa3 \
    9f8fc5960636a347f84951ea3fdaa2ee20555d27cff8987273361f792ca3873e 16
incomplete 'sample::@example3#d.example.2' 16
sed 's/prior(3) == 2/unknown(3) == 2/' "$work/local" > "$body"
refused
cp "$work/local" "$body"
sed 's/bumped(3) == 4/prior(3) == 2/' "$work/public" > "$spec"
refused
cp "$work/public" "$spec"
cat >> "$body" <<'SOURCE'

fn place(out: &mut [u8; 2], value: u8) -> u8
    ensures out[0] == value
    ensures result == out[0]
{
    out[0] = value;
    value
}
example place([1, 2] => [3, 2], 3) == 3;
example place([1, 2] => [2, 2], 3) != 3;
SOURCE
reference a32acf8b71deab404dc56ba8ba102de80badcf5fcf499a05721b3063dca18293 \
    e97a161dba42b4d952bfd248e5de897b4a0c2b24e3d119f203441daedf675b5a 25
accepted 25
cp "$body" "$work/loan"
sed 's/ => \[3, 2\]//' "$work/loan" > "$body"
refused
sed 's/\[2, 2\], 3) != 3/[2, 2], 3) == 3/' "$work/loan" > "$body"
reference b4b0927612adac252441208afccd59de2488b726277f8a39a2953f6685974a37 \
    568d832daec5f40b67d077da3e176bc749dde3e41c6af20d0a1c4dd6562808c4 25
incomplete 'sample::@example6#d.example.2' 25
cp "$work/loan" "$body"
cat >> "$body" <<'SOURCE'

fn bumped(x: u8) -> u8
    ensures result == x
{
    x
}
example bumped(0) == 0;
SOURCE
refused

# Only decimal mathematical integers have the extended text bound.
sed '/^fn prior/,$d' "$work/local" > "$body"
cat >> "$spec" <<'SOURCE'

pub spec fn epoch() -> int {
    12345678901234567890123456789012345678901234567890123456789012345678901234567
}
SOURCE
reference 9ea43f3711e70bfaef35c44b8dfa8212378de36ed9fc682f49b5f90153cb3dea \
    56678326baa58664b78d5652a548c0c9fc637dc0c2059ff78e391cc1be58d870 8
accepted 8
check 1 source-archive-candidate-v30 "$pkg" "$lock"
cp "$spec" "$work/wide"
sed 's/^    123/    223/' "$work/wide" > "$spec"
check 1 "$source" "$pkg" "$pin"
reference 7afe95ab344a2364b6e2f330fafd40932c735bb0a3bd5fcf72bf16ccb14a6598 \
    78b97ffd4b2a8d2732ca6a3639a127d3d850d165c5b48746d26818979ab35278 8
accepted 8
for edit in 's/epoch() -> int/epoch() -> u64/' '/^    123/s/$/u64/' \
    's/^    123/    0123/' 's/^    123/    12_3/'; do
    sed "$edit" "$work/wide" > "$spec"
    refused
done
sed '/^    ensures result == x + 1;/s/;/\
    ensures epoch() == 0;/' "$work/wide" > "$spec"
reference 4a36ecd8b9e401c37762a6556dc7cae2851c2a3f194df266b6d519b4fa7befbe \
    14e3b7538d979cb75b0d1301cc2d56e1f081490a8d35dc5a5f01658c6a2d9772 9
incomplete 'sample::bumped#s1.postcondition.2' 9
cp "$work/wide" "$spec"
sed 's/^    123.*/    12345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678/' "$work/wide" > "$spec"
reference 7b194cba6ab2d12834cc7b13e4903e3a103a79a165a68d794d053c8401263dd5 \
    ce46e1c53180d3641da4993745a6dadb36a84fbc318d14ddf1d259c9823039c2 8
accepted 8
cp "$spec" "$work/max"
sed '/^    123/s/$/9/' "$work/max" > "$spec"
refused

# Typed quantifiers bind every mathematical integer. Each indexed
# expression under such a binder still requires a bounds proof.
cp "$work/wide" "$spec"
cat >> "$spec" <<'SOURCE'

pub spec fn any(value: int) -> bool {
    exists |i: int| i == value
}

pub spec fn every(value: int) -> bool {
    forall |i: int| i == value ==> value == i
}

pub spec fn many(x: int) -> bool {
    forall |i: int| exists |j: int| j == i && i == x
}
SOURCE
reference 020f9655342f69e8dc12ffeebb2335a2470502c03df484efdeb1e5c52b7ff455 \
    cf1962d547c21fd7129b91aed67bae09d42510a3f47a221ad2fbb30f21d72d62 8
accepted 8
cp "$spec" "$work/typed"
for edit in 's/exists |j: int| j == i/exists |j: int| missing == i/' \
    's/exists |j: int| j == i/exists |i: int| i == i/' \
    's/exists |i: int| i == value/exists |value: int| value == value/' \
    's/exists |i: int| i == value/exists |i: u8| i == value/'; do
    sed "$edit" "$work/typed" > "$spec"
    refused
done
sed '/^    ensures result == x + 1;/s/;/\
    ensures forall |i: int| i == i;/' "$work/typed" > "$spec"
reference 8ed25db739812759ec3b79d1666fe56fbc506b055f897c5df25a89359ca7cf63 \
    7cb82bcebad5f0ee4dd0067127ecf3b79786ebb99d45806e2ad7f08f43fbe105 9
accepted 9
sed '/^    ensures result == x + 1;/s/;/\
    ensures forall |i: int| i >= 0;/' "$work/typed" > "$spec"
reference 07a33edd583f936a3e14d23042f48aa9bece8f4b4b4ef146235480d434f44b39 \
    8a5942e97b3c68ad795af973b0de9639199abb28ed3e18616902907049887c20 9
incomplete 'sample::bumped#s1.postcondition.2' 9
cp "$work/typed" "$spec"
cat >> "$spec" <<'SOURCE'

pub spec fn all(data: [u8; 3]) -> bool {
    forall |i: int| data[i] == data[i]
}
SOURCE
reference 495c1bf49bb6f3af8266e1401791a7911b4e7cae72d0216beb2342fa4ae39fde \
    534f70c8fa58d6abc173c4b963d670521de7ceb0785d490fca421771008c3a61 10
incomplete 'sample::all#d.spec_wf.1' 10
grep -Fxq 'open sample::all#d.spec_wf.2' "$work/out"
echo 'Private examples, long decimals and typed integer quantifiers passed.'
