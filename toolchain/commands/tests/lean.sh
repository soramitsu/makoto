# The Lean profile: `prove`, `check`, `build --release` and `verify` with the
# pinned Lean. The part needs its installation, whose place is in $elan.
. "$tests/lib.sh"
[ -d "$elan" ] || { echo "lean.sh: no Lean installation at $elan" >&2; exit 1; }
export ELAN_HOME=$elan KAMOTSU_JOBS=1
profile=saniwa/0.1
package good good -
file good/src/main.mkt 'fn add(a: u8, b: u8) -> u8
    requires a <= 100 && b <= 100
    ensures result == a + b
{
    a + b
}

fn main() -> u8 { add(3, 4) }'
cd good
run check
json check
run prove
json prove
show Kamotsu.lock
run prove --item main::add
run explain 'main::add#s0.overflow.1'
run proof-coverage
run build
run build --release
run build --release --locked
run verify target/release/good.ofuda target/release/good
run prove --native-proofs
run check
cd ..
note 'A script of the package, then a goal that it does not fit'
package script script -
file script/src/main.mkt 'fn half(a: u8) -> u8
    requires a <= 100
    ensures result <= 50
{
    a / 2
}

fn main() -> u8 { half(8) }'
file script/src/main.proof.mkt 'open'
cd script
run prove
run check
cd ..
note 'A goal that Lean does not prove'
package open open -
file open/src/main.mkt 'fn small(a: u8) -> u8
    ensures result <= 9
{
    a
}

fn main() -> u8 { small(8) }'
cd open
run check
run prove
json prove
run build --release
