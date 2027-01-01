# A program that is built, tested and released under approvals that name the
# measured tools. The package is that of a Rust test at
# revision 48cecfbf that ran on Linux alone.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
package demo demo -
cd demo
file src/main.mkt 'mod word;
fn main() -> u8 { word::value() }
#[test]
fn answer() { let x = word::value(); assert x == 12; }'
file src/word.mkt 'pub fn value() -> u8 { 12 }'
file src/word.spec.mkt 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
ended() { status=0; "$1" || status=$?; note "$1 ended with $status"; }
json plan
checked=$(approval check)
json test --coverage --expect-plan "$checked"
cp target/coverage/lcov.info ../interpreted
note 'The approval of a native build names its tools'
json plan --resolve-tools --emit ../native.json --for build
native=$(approval build)
if [ "$native" != "$checked" ] && [ "$native" = "$(approval 'test --native')" ]; then note 'one approval for the build and the native tests, and another for the check'; fi
json build --expect-plan "$checked"
json build --expect-plan "$native" --plan-file ../native.json
ended target/debug/demo
json test --native --coverage --expect-plan "$native"
if cmp -s target/coverage/lcov.info ../interpreted; then note 'The coverage is that of the interpreter'; fi
note 'The release'
json plan --release --emit ../release.json --for release
approved=$(approval 'build --release')
json build --release --unreviewed --expect-plan "$approved" --plan-file ../release.json
json verify --unreviewed target/release/demo.ofuda target/release/demo
ended target/release/demo
# In words, so that the transcript learns the digest of the recipe.
run build --release --unreviewed --locked
# The reasons name the digest of Kamotsu.lock, which names the toolchain.
"$tool" --message-format json why --rebuild native > ../why
note "The last release was recorded with $(grep -o '"exit_code":[0-9]*' ../why)"
{ cat target/release/demo; printf '\0'; } > ../altered
json verify --unreviewed target/release/demo.ofuda ../altered
