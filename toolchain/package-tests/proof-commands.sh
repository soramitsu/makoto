# No command compiles, runs or tests a program with an open goal, and only a
# release writes a lock. An assumption is refused although the manifest asks
# for it to be allowed.
. "$here/lib-proof.sh"
file wrong/Kamotsu.toml '[package]
name = "correctness"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[capabilities]
io = true'
file wrong/src/main.mkt 'fn wrong() -> u8 ensures result == 7 { 8 }

fn main() uses io { print_str("started"); }

#[test]
fn smoke() { assert true; }'
nothing() { for made in target/debug/$2 target/release Kamotsu.lock; do must test ! -e "$1/$made"; done; }
for words in check build run test 'test --native'; do
    # The words have no blanks.
    # shellcheck disable=SC2086
    json --package wrong $words
    if [ "$words" = run ]; then must test ! -s "$log/$step.out"; brief_err; else brief; fi
    nothing wrong correctness
done
once wrong/src/main.mkt '{ 8 }' '{ 7 }'
json --package wrong check
brief
json --package wrong run
must test "$(cat "$log/$step.out")" = started
brief_err
json --package wrong test
brief
must test ! -e wrong/Kamotsu.lock
unpublished wrong
note 'A release records the open goal in its lock'
once wrong/src/main.mkt '{ 7 }' '{ 8 }'
json --package wrong build --release --unreviewed
brief
unpublished wrong
grep '^saniwa_profile' wrong/Kamotsu.lock | record 'the profile'
awk '/^\[\[obligation\]\]/ { id = ""; next } /^id = "main::wrong#/ { id = $0; print } id != "" && /^(status|proof|evidence) = / { print }' wrong/Kamotsu.lock | record 'the entry of the open goal'

copy "$root/examples/transfer" assumed
rm assumed/Kamotsu.lock
once assumed/Kamotsu.toml 'allow_unproven_assumptions = false' 'allow_unproven_assumptions = true'
once assumed/src/main.mkt 'mod bank;
' 'mod bank;

fn unused() { assume true; }
'
for words in check build run test; do
    json --package assumed $words
    if [ "$words" = run ]; then must test ! -s "$log/$step.out"; brief_err; else brief; fi
done
nothing assumed transfer
