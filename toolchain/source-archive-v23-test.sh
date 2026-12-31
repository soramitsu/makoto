#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v23.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v23
source=source-archive-v23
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
    printf 'makoto-source-archive/23 archive-coverage-v183 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/lemmas
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "binding_scope"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub struct Pair { pub code: u8, }
pub struct Other { pub code: u8, }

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
SOURCE
cat > "$pkg/src/sample.proof.mkt" <<'SOURCE'
lemma lower(p: Pair, n: int)
    requires n >= 0
    ensures n >= 0
    ensures n + 1 >= 1
{
}
lemma nested(p: Pair, q: Other, n: int)
    requires n >= 0
    ensures n + 1 >= 1
    ensures n >= 0
    decreases n
{
    if n > 0 {
        nested(p, q, n - 1);
        let m = n - 1;
        if m == 0 {
            lower(p, m);
        } else {
            assert m >= 0;
        }
        assert m + 1 == n;
    }
}
SOURCE
proof=$pkg/src/sample.proof.mkt
cp "$proof" "$work/valid"
accept() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q '^total 17 .* open 0$' "$work/out"
}
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
reference 388cbb17c5f0c468a5425b6b3eb63a4310d0485326db74cdf5b6f246da64bf73 \
    0f0e4b209855ddbd1ef455a80c4bdf74755562098762410113b21c75318808be 17
accept
check 1 source-archive-candidate-v22 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# A recursive call requires its own measure. Parameter declarations,
# local scopes and the incoming argument types must be respected.
for edit in '/decreases n/d' 's/lower(p, m)/lower(q, m)/' \
    's/let m = n - 1/let m = m - 1/' '/let m =/p' \
    's/lower(p, m)/lower(p, p.code)/' 's/nested(p, q, n - 1)/nested(p, q, p.code)/'; do
    sed "$edit" "$work/valid" > "$proof"
    refused
done
sed '$d' "$work/valid" > "$proof"
printf '    assert m + 1 == n;\n}\n' >> "$proof"
refused
sed 's/lower(p, m)/lower(p, p.code as int)/' "$work/valid" > "$proof"
reference b0d32ee6e6414321b1de1f831e2a25b024361c9fecd218ca597c5559d7b24f5f \
    f8842240393340d99d66440b0bd98621cfe0781302f8255ebbee7d38f6961c09 17
accept
sed 's/lower(p, m)/lower(p, p.code + 1)/' "$work/valid" > "$proof"
reference 53ca211e79a54a2d65c2fa28a99d651269268d467a41c2ec2ecb2a8cc77ae33d \
    ee6994bc5579570235412283489a5131779089a3fbda7d79c8ddeac890e6c5c1 17
accept
sed '1,5s/n: int/n: u8/;1,5s/n + 1 >= 1/n <= 255/;s/lower(p, m)/lower(p, 254)/' "$work/valid" > "$proof"
reference 1d1d6fe7738e5eab0b72acbb80bb041a47ba14a0c8d6622be0fe7f1d17b4f6d0 \
    44d6bbeba587fe23b27774e3b7ec51537507744c1001eb0c033b466a3ee67580 17
accept
cp "$proof" "$work/machine"
for bad in 256 254u16 'p.code + 1'; do
    sed "s/lower(p, 254)/lower(p, $bad)/" "$work/machine" > "$proof"
    refused
done

# The precondition, recursive decrease and each nested assertion must
# be established separately before a candidate is issued.
sed 's/lower(p, m)/lower(p, m - 1)/' "$work/valid" > "$proof"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 335b3915be91654383cf68842eafad78010c994fac1b1acea655b32060970804 \
    815fd2a32aebe09b68057e630c52c56aa986a014e5d5f509e952e1750aba9e84 17
incomplete 'sample::nested#s4.precondition.1' 17
sed 's/nested(p, q, n - 1)/nested(p, q, n)/' "$work/valid" > "$proof"
reference d1cc5cd2ef0c37959b08de257deb675ab7b9c0d3fee7196d9f5ece084eb1c881 \
    72e8396934efaefcc56490f24acb0bb2cb0e2c2f7d41a6a24755b91dd252544a 17
incomplete 'sample::nested#s1.termination.1' 17
sed 's/assert m >= 0/assert m == 0/' "$work/valid" > "$proof"
reference c7ce8a3c26a691e6bd1917b9656c13fdad79b8a76a8823b22a05003a75808c53 \
    baf0410d240c83c0b982b4e2dac167358a33df5358a1456ec7519a1fd9ee489d 17
incomplete 'sample::nested#s5.assert.1' 17
echo 'Nested lemma calls, scoped facts and rejection controls passed.'
