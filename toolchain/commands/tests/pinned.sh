# `build --release` of a root whose sources are all pinned, which ships them
# in NAME.sources, and `verify` of that release with sound and changed ones.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
# With the witness store, which is below the test's own home directory. The
# build history names what the store had for each goal.
unset KAMOTSU_EVIDENCE_CACHE
profile=makoto-linear/4 language=0.2.0
repository leaf
package repos/leaf leaf word
file repos/leaf/src/word.spec.mkt '/// The sum of a and one.
pub fn after(a: u8) -> u8
    requires a <= 200
    ensures result == a + 1;

example after(1) == 2;
example after(1) != 3;'
file repos/leaf/src/word.mkt 'pub fn after(a: u8) -> u8 { a + 1 }'
commit leaf 0.1.0
repository app
package repos/app app - leaf=../leaf
file repos/app/src/main.mkt 'fn main() -> u8 { word::after(11) }'
commit app 0.1.0
catalog repos/sources.toml app-0.1.0 leaf-0.1.0
mkdir control
cd control
json fetch --catalog ../repos/sources.toml --root app
bound=$(member source_lock)
[ -n "$bound" ] || bound=$(sed -n 's/.*(\(sha256:[0-9a-f]*\)).*/\1/p' "$log/$step.out" | head -1)
run build --release --unreviewed
tree target/release/app.sources
run why --rebuild search
run build --release --unreviewed
# The history that the first release wrote is read again and compared.
run why --rebuild search
run why --rebuild native
json build --release --unreviewed
status=0
target/release/app || status=$?
note "the program ended with $status"
printf '[specification]\nreview_attestations = 0\n' > ../open.toml
run verify target/release/app.ofuda target/release/app
run verify target/release/app.ofuda target/release/app --policy ../open.toml --unreviewed
json verify target/release/app.ofuda target/release/app --policy ../open.toml --unreviewed --expect-source-lock "$bound"
run verify target/release/app.ofuda target/release/app --expect-source-lock "sha256:$(printf '%064d' 0)"
note 'In a directory without a source lock, and in one with another lock'
mkdir ../empty ../other
cd ../empty
run verify ../control/target/release/app.ofuda ../control/target/release/app --policy ../open.toml --unreviewed
cd ../other
json fetch --catalog ../repos/sources.toml --root leaf
run verify ../control/target/release/app.ofuda ../control/target/release/app
cd ../empty
note 'Shipped sources that were changed'
cp -RL ../control/target/release ../copy
leaf=$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-0.1.0")
source=../copy/app.sources/objects/$leaf/src/word.mkt
edit "$source" 'a + 1' '1 + a'
run verify ../copy/app.ofuda ../copy/app
edit "$source" '1 + a' 'a + 1'
mv "../copy/app.sources/objects/$leaf" ../moved
run verify ../copy/app.ofuda ../copy/app
mv ../moved "../copy/app.sources/objects/$leaf"
mv ../copy/app.sources ../moved
run verify ../copy/app.ofuda ../copy/app
mv ../moved ../copy/app.sources
run verify ../copy/app.ofuda ../copy/app --policy ../open.toml --unreviewed
