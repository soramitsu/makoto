# Invariants and trait contracts that are owed at every place where a program
# could break them (kotowari/09 section 4, S2-7 and S2-9).
. "$here/lib.sh"
note 'The domain of a predicate in an invariant, and every write and construction'
source='
spec fn digit(n: u8) -> bool requires n <= 255 { n < 10 }
struct Counter { n: u8 } invariant |c| digit(c.n) && forall |i in 0..c.n| i < 9
fn reset(c: &mut Counter) { c.n = 9; }
fn main() {
    let mut c = Counter { n: 1 };
    reset(&mut c);
}'
library() { # NAME
    rm -rf "$1"
    copy "$fixtures/services/s2_09_invariant_broken_then_restored" "$1"
    printf '\n[library]\nmodules = ["counter"]\n' >> "$1/Kamotsu.toml"
    rm "$1/src/main.mkt"
    file "$1/src/counter.mkt" "$source"
}
library good
accepted good
cd good
policy verifier-policy.toml
name=s2_09_invariant_broken_then_restored
json build --release --unreviewed
brief
release_files "$name" library
json verify --unreviewed --policy verifier-policy.toml "$release_certificate" "$release_artifact"
brief
cd ..
changing=src/counter.mkt pkg=bad
for edit in 'n <= 255:n < 255' 'c.n = 9:c.n = 10' 'i < 9:i < 8' 'n: 1 }:n: 12 }'; do
    library bad
    case "$edit" in
        'n: 1 }'*) change 'n: 1 }' 'n: 12 }' ;;
        *) change "${edit%%:*}" "${edit#*:}" ;;
    esac
    open_goals bad
done
changing=

note 'An implementation has to keep each promise of the trait, for new contents'
pkg=promise
copy "$fixtures/services/s2_07_impl_requires_stronger" promise
file promise/src/main.mkt 'trait Set {
    fn set(&mut self, arg: u8) -> u8
        ensures result == old(self).level
        ensures self.level == arg; // <- impl_contract
}
struct Gauge { level: u8 }
impl Set for Gauge {
    fn set(&mut self, n: u8) -> u8
        ensures result == old(self).level
        ensures self.level <= n
    {
        let before = self.level;
        self.level = n;
        before
    }
}
fn main() {}'
marked promise impl_contract
open_goals promise
change 'ensures self.level <= n' 'ensures self.level == n'
accepted promise
json --package promise prove
brief every

note 'A law that an implementation states again is not a weaker law'
pkg=law
copy "$fixtures/services/s2_07_impl_requires_stronger" law
file law/src/main.mkt 'trait Ranked {
    spec fn le(x: Self, y: Self) -> bool;
    lemma reflexive(x: Self) ensures Self::le(x, x); // <- lemma
}
struct Key { rank: u8 }
impl Ranked for Key {
    spec fn le(a: Key, b: Key) -> bool { a.rank < b.rank }
    lemma reflexive(k: Key) ensures true {}
}
fn check<T: Ranked>(x: &T) {
    proof { T::reflexive(x); }
    assert T::le(x, x);
}
fn main() { let key = Key { rank: 2 }; check(&key); }'
marked law lemma
open_goals law
change 'a.rank < b.rank' 'a.rank <= b.rank'
accepted law
change 'ensures true {}' 'requires k.rank == 0 ensures true {}'
open_goals law
