# The short lessons that `--classroom` adds to diagnostics, and the hint
# about closed tests that comes without it. Neither changes what passes.
. "$here/lib.sh"
lesson() { # DIRECTORY CODE
    language=0.2.0 profile=makoto-linear/4
    package "$1" lesson cats
    language='' profile=
    printf '%s\n' "$2" > "$1/src/cats.mkt"
}
note 'The same diagnostic with a lesson'
lesson type 'fn paws() -> u8 { true }'
cd type
json check
json --classroom check
run check
run check --classroom
cd ..
note 'An index'
lesson index 'fn snack(bowl: &[u8]) -> u8 { bowl[0] }'
json --package index check --classroom

note 'Two assertions of a closed test'
closed='fn sample() -> u8 { 7 }
#[test]
fn count() {
    let x = sample();
    assert x > 0;
    assert x == 7;
}'
lesson closed "$closed"
cd closed
json test
json test --classroom
must test ! -e Kamotsu.lock
edit Kamotsu.toml makoto-linear/4 makoto-linear/5
json test --classroom
edit src/cats.mkt 'x == 7' 'x == 9'
json test --classroom
cd ..
note 'A lock keeps the profile'
lesson locked "$closed"
cd locked
json prove
# Two status lines have the digest of this build of the tool.
grep -v '"component":"Saniwa"' "$log/$step.out" > "$log/kept"
mv "$log/kept" "$log/$step.out"
cp Kamotsu.lock ../lock
edit Kamotsu.toml makoto-linear/4 makoto-linear/5
json check
must cmp Kamotsu.lock ../lock
cd ..
note 'An assertion outside of the test'
lesson helper 'fn check_count(x: u8) { assert x == 7; }
#[test]
fn visit() { check_count(7); }'
json --package helper check --classroom

note 'The limits of constants'
lesson steps 'const fn count() { for i in 0usize..1000001usize {} }
const ANSWER: () = count();'
json --package steps check --classroom
lesson chain "$(awk 'BEGIN { for (i = 0; i < 32; i++) print "const fn paw" i "() -> u8 { paw" i + 1 "() }"; print "const fn paw32() -> u8 { 1 }" }')"
json --package chain check
