# The commands that judge proofs: `check`, `prove`, `proof-coverage`, `audit`
# and `lint`, on small packages that are accepted, open, wrong or assumed.
. "$tests/lib.sh"
# The order of the verdicts depends on nothing but the goals.
export KAMOTSU_JOBS=1
profile=makoto-linear/4 language=0.2.0
package good good -
file good/src/main.mkt '/// The sum of a and b.
fn add(a: u8, b: u8) -> u8
    requires a <= 100 && b <= 100
    ensures result == a + b
{
    a + b
}

fn total(n: u8) -> u8
    requires n <= 10
    ensures result <= 20
{
    let mut sum: u8 = 0;
    let mut i: u8 = 0;
    while i < n
        invariant i <= n && sum == 2 * i
        decreases n - i
    {
        sum = add(sum, 2);
        i = i + 1;
    }
    sum
}

#[test]
fn adds() { let sum = add(2, 3); assert sum == 5; }

fn main() -> u8 { total(3) }'
cd good
run check
json check
run prove
json prove
show Kamotsu.lock
run prove --item main::total
run prove --item main::nothing
run prove --item main
export KAMOTSU_EVIDENCE_CACHE=$work/store
run prove --item main::total --report ../report.json
export KAMOTSU_EVIDENCE_CACHE=off
show ../report.json
witnesses ../report.json ../store
rm -rf ../store
run prove --export ../requests
tree ..
run proof-coverage
json proof-coverage
run audit
json audit
run lint
json lint
run explain
run prove --search
run prove --item
run prove --what
run check extra
note 'A goal that has changed since the lock was written'
edit src/main.mkt 'result <= 20' 'result <= 21'
run check
run prove
show Kamotsu.lock
cd ..

note 'Goals that stay open'
package open open small
file open/src/small.mkt '/// Not every byte is small.
pub fn small(a: u8) -> u8
    ensures result <= 9
{
    a
}

pub fn double(a: u8) -> u8 { a + a }'
cd open
run check
json check
run prove
json prove
show Kamotsu.lock
run prove --item small::double --export ../requests
tree ../requests
for path in ../requests/*; do show "$path"; done
run prove --export ../requests
run proof-coverage
run audit
run --classroom prove
cd ..

note 'An assumption'
# A program whose public function has the contract file that the policy asks for.
package full full -
file full/src/small.spec.mkt 'pub fn small(a: u8) -> u8
    requires a <= 200
    ensures result == a + 1;

example small(1) == 2;
example small(1) != 3;'
file full/src/small.mkt 'pub fn small(a: u8) -> u8 { a + 1 }'
file full/src/main.mkt 'mod small;
fn main() -> u8 { small::small(6) }'
run --package full check
run --package full prove
run --package full audit
run --package full proof-coverage

note 'An assumption in the source'
package assumed assumed small
file assumed/src/small.mkt 'pub fn small(a: u8) -> u8
    ensures result <= 9
{
    assume(a <= 9);
    a
}'
cd assumed
run check
json check
run prove
run audit
run proof-coverage
cd ..

note 'Sources that are refused'
package wrong wrong small
for body in 'pub fn a() -> u8 { word }' 'pub fn a( -> u8 { 1 }' 'pub fn a() -> u8 { 1u16 }' \
    'pub fn a(v: &Vec<u8>) -> u8 { v[0] }' 'pub fn a() { let x: u8 = 1; }'; do
    file wrong/src/small.mkt "$body"
    run --package wrong check
    json --package wrong check
    run --package wrong prove
    run --package wrong lint
done
file wrong/src/small.mkt 'pub fn a() -> u8 {	word }'
run --package wrong check
