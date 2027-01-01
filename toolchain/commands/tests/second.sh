# Lean proves what the native checker leaves open in `check` and `build`, or
# everything when that checker may not run at all. The commands then need the
# same answers about the goals as after a native run. The part needs the
# installation of Lean, see lean.sh.
. "$tests/lib.sh"
[ -d "$elan" ] || { echo "second.sh: no Lean installation at $elan" >&2; exit 1; }
export ELAN_HOME=$elan KAMOTSU_JOBS=1
profile=saniwa/0.1
each() {
    cd "$1"
    run check
    json check
    run check --strict-dependencies
    run build
    run proof-coverage
    json proof-coverage
    cd ..
}
# The native checker has no schema for the measure of this definition.
recursive='spec fn any(n: int) -> bool
    decreases n
{
    n > 0 && exists |i in 0..n| any(i)
}
'
note 'A definition that only Lean admits'
package range range -
file range/src/main.mkt "$recursive
fn main() {}"
each range
note 'The same with the rules of 0.2'
(language=0.2.0 profile=saniwa/0.2; package newer newer -)
file newer/src/main.mkt "$recursive
fn main() {}"
each newer
note 'The policy of the package accepts only the kernel of Lean'
package only only -
file only/src/main.mkt 'fn main() { assert 1 == 1; }'
file only/Kotowari.toml '[policy]
kernels = ["sha256:22cee23aafb94c876e0949658fa38114f6d09650fe53572ceccbf0d0e191aeff"]'
each only
note 'One of two goals is for Lean'
package mixed mixed -
file mixed/src/main.mkt 'lemma swapped(x: u32, m: u32)
    ensures (x & m) == (m & x)
{
}

lemma larger(a: int)
    ensures a + 1 > a
{
}

fn main() {}'
each mixed
note 'A goal that Lean does not prove either, without the native checker'
package false false -
file false/src/main.mkt "$recursive
fn main() { assert any(3) == any(4); }"
each false
note 'A library, whose contracts and examples are judged by the same goals'
package bare bare word
file bare/src/word.mkt "pub $recursive
pub fn value() -> u8 { 12 }"
each bare
