# `build --release`, `verify` and `review` on a small program with a
# dependency, and what each of them refuses.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/4 language=0.2.0
package leaf leaf word
file leaf/src/word.spec.mkt '/// The sum of a and one.
pub fn after(a: u8) -> u8
    requires a <= 200
    ensures result == a + 1;

example after(1) == 2;
example after(1) != 3;'
file leaf/src/word.mkt 'pub fn after(a: u8) -> u8 { a + 1 }'
package app app - leaf=../leaf
file app/src/main.mkt 'fn main() -> u8 { word::after(11) }'
cd app
run build --release
run build --release --unreviewed
tree .
run build --release --unreviewed
run build --release --unreviewed --locked
json build --release --unreviewed --locked
status=0
target/release/app || status=$?
note "the program ended with $status"
run verify
run verify a b c
run verify target/release/app.ofuda none
run verify none target/release/app
run verify target/release/app.ofuda target/release/app
json verify target/release/app.ofuda target/release/app
run verify target/release/app.ofuda target/release/app --expect-source-lock word
run verify target/release/app.ofuda target/release/app --expect-source-lock sha256:0000000000000000000000000000000000000000000000000000000000000000
run verify target/release/app.ofuda target/release/app --policy none
printf '[specification]\nreview_attestations = 0\n' > ../open.toml
printf '[specification]\nreview_attestations = 0\nnegative_examples = 2\n' > ../two.toml
run verify target/release/app.ofuda target/release/app --policy ../open.toml
json verify target/release/app.ofuda target/release/app --policy ../open.toml
run verify target/release/app.ofuda target/release/app --policy ../open.toml --unreviewed
json verify target/release/app.ofuda target/release/app --policy ../open.toml --unreviewed
run verify target/release/app.ofuda target/release/app --policy ../two.toml --unreviewed
run audit target/release/app.ofuda
run review
json review
note 'Another program, a changed certificate and a changed source'
mkdir ../copy
cp target/release/app.ofuda ../copy/ofuda
cp target/release/app ../copy/app
printf x >> ../copy/app
run verify ../copy/ofuda ../copy/app
cp -R target/release/app.evidence ../copy/ofuda.evidence
run verify ../copy/ofuda ../copy/app --policy ../open.toml --unreviewed
cp target/release/app ../copy/app
edit ../copy/ofuda makoto-linear/4 makoto-linear/3
run verify ../copy/ofuda ../copy/app
printf '{}' > ../copy/ofuda
run verify ../copy/ofuda ../copy/app
edit src/main.mkt 11 12
run verify target/release/app.ofuda target/release/app
run build --release --unreviewed --locked
cp Kamotsu.lock ../lock
printf 'word\n' >> Kamotsu.lock
run build --release --unreviewed --locked
rm Kamotsu.lock
run build --release --unreviewed --locked
cp ../lock Kamotsu.lock
run build --release --unreviewed
note 'A goal that stays open'
edit src/main.mkt 12 212
run build --release --unreviewed
json build --release --unreviewed
tree target
