# Libraries that a package names by their path: one library that two others
# share, edits of its source, graphs that are refused, and a release that
# binds the sources of the whole graph.
. "$here/lib.sh"
word='pub fn value() -> u8 { 12 }
#[test]
fn sample() { let x = value(); assert x == 12; }'
word_spec='pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
number_spec='pub fn from_leaf() -> u8 ensures result == 12;
example from_leaf() == 12;
example from_leaf() != 11;'
text() { printf '%s\n' "$1" | sed "s/12/$2/g"; }
begin() { cd "$work"; mkdir "$1"; cd "$1"; note "$2"; }
sources() { sed -n 's/^{.*"kind":"check".*"sources":"\([^"]*\)".*/\1/p' "$log/$step.out"; }

begin shared 'A library that two others share'
package word word word
package middle middle number word=../word
file middle/src/number.mkt 'pub fn from_leaf() -> u8 { word::value() }'
package app app - word=../word middle=../middle
file app/src/main.mkt 'mod number;
fn main() -> u8 { number::from_leaf() }'
values() { # NUMBER
    text "$word" "$1" > word/src/word.mkt
    text "$word_spec" "$1" > word/src/word.spec.mkt
    text "$number_spec" "$1" > middle/src/number.spec.mkt
}
values 12
for name in word app; do
    json --package $name test
    must test "$(grep '"kind":"test"' "$log/$step.out" | grep -c '"name":"word::sample"')" = 1
    brief
done
run --package app run
run --package word run
json --package word build
brief
json --package app build
brief
program app/target/debug/app
json --package app check
before=$(sources)
note 'An edit of the shared library'
values 13
run --package app run
json --package app check
after=$(sources)
must test -n "$before" -a -n "$after" -a "$before" != "$after"
json --package app build
brief
program app/target/debug/app
json --package app test --native
brief
note 'Its contract does not hold'
edit word/src/word.mkt '{ 13 }' '{ 14 }'
json --package app run
if grep '"kind":"run"' "$log/$step.out" >&2; then exit 1; fi
brief

begin refused 'A capability, a second owner of a module, a cycle and another name'
package word word word
package app app - word=../word
printf '\n[capabilities]\nio = true\n' >> app/Kamotsu.toml
file word/src/word.mkt 'pub fn log() uses io { println(); }'
run --package app check
file word/src/word.mkt "$word"
file app/src/word.spec.mkt 'pub fn value() -> u8;'
run --package app check
rm app/src/word.spec.mkt
package word word word word=../word
run --package app check
package word other word
run --package app check

begin policy 'A policy of a library that a package only reaches'
package word word word
printf '\n[verification]\nverified_codegen = true\n' >> word/Kamotsu.toml
package middle middle number word=../word
: > middle/src/number.mkt
package app app - middle=../middle
for name in word middle app; do
    for command in check build 'build --release --unreviewed'; do
        # The options have no blanks.
        # shellcheck disable=SC2086
        run --package $name $command
        must grep -q 'O0918' "$log/$step.err"
    done
    unpublished $name
done

begin examples 'An example of a program does not count for a library'
package word word word
file word/src/word.mkt 'pub fn value(x: u8) -> u8 { x }'
contract='pub fn value(x: u8) -> u8 ensures result == x;
example value(1) == 1;
example value(1) != 2;'
file word/src/word.spec.mkt "$contract"
file word/Kotowari.toml '[specification]
positive_examples = 2'
package middle middle number word=../word
: > middle/src/number.mkt
package app app - middle=../middle
file app/src/main.spec.mkt 'example word::value(2) == 2;'
run --package app check
file word/src/word.spec.mkt "$contract
example value(3) == 3;"
run --package app check

begin release 'A library of the graph in a release'
package word word word
file word/src/word.spec.mkt "$word_spec"
package middle middle number word=../word
: > middle/src/number.mkt
package outer outer outer middle=../middle
: > outer/src/outer.mkt
json --package outer build --release --unreviewed
brief
sed -n '/^\[dependencies\]/,/^$/p' outer/Kamotsu.lock | sed 's/sha256:[0-9a-f]*/a digest/' | record 'the dependencies in the lock'
cd outer
certificate=target/release/outer.ofuda artifact=target/release/outer
flat $certificate > "$log/flat"
grep -E '^\.(package\.kind|entry_points|codegen\.(native|reproducible))' "$log/flat" | record 'the certificate'
grep -E '^\.(obligations\[[0-9]+\]\.id "word::value#|sources\.files\[[0-9]+\]\.path )' "$log/flat" | sed 's/\[[0-9]*\]/[]/' | record 'goals and sources of the library'
must test ! -x $artifact
must grep -qxF ".core \"sha256:$(digest_of core $artifact)\"" "$log/flat"
note 'The artifact is the Core that the certificate names'
note 'Verification with no other program'
whole=$tool
without_path "$work/none"
verify() { json verify "$@"; brief; }
verify $certificate $artifact
verify --unreviewed $certificate $artifact
tail -c +2 $artifact > wrong-core
verify --unreviewed $certificate wrong-core
note 'A policy that changes nothing is a source too'
file ../word/Kotowari.toml '# changed'
verify --unreviewed $certificate $artifact
json build --release --unreviewed --locked
brief
rm ../word/Kotowari.toml
verify --unreviewed $certificate $artifact
tool=$whole
cd ..
must test ! -e middle/Kamotsu.lock

note 'A program of the graph in a release'
package app app - middle=../middle
file app/src/main.mkt 'fn main() -> u8 { word::value() }'
json --package app build --release --unreviewed
brief
json --package app verify --unreviewed app/target/release/app.ofuda app/target/release/app
brief
program app/target/release/app
must test ! -e middle/Kamotsu.lock
