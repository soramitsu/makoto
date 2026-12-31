# Graphs and manifests that are refused, and sources that do not compile.
. "$tests/lib.sh"
profile=makoto-linear/3
diamond . -
cd app
both() { run plan; json why leaf; }
note 'A directory that does not exist'
package ../right right right leaf=../missing
both
note 'A cycle'
package ../right right right leaf=../leaf
package ../leaf leaf word left=../left
both
note 'Two directories of one name'
package ../leaf leaf word
package ../another leaf word
package ../right right right leaf=../another
both
note 'Two owners of a module'
package ../right right right other=../other
package ../other other word
both
note 'Names that differ in case only'
package ../right right right capital=../capital
package ../capital capital Word
both
note 'A dependency without its source or with a manifest that cannot be read'
package ../right right right
rm -f ../right/src/right.mkt
both
package ../right right right leaf=../leaf
cp ../leaf/Kamotsu.toml ../kept.toml
file ../leaf/Kamotsu.toml '['
both
mv ../kept.toml ../leaf/Kamotsu.toml
note 'A companion of a module that a dependency owns, and a program without its main module'
file src/word.spec.mkt ''
both
rm -f src/word.spec.mkt
mv src/main.mkt src/lib.mkt
both
mv src/lib.mkt src/main.mkt
note 'A name that differs from the key, a program and an absolute path'
package ../right right right leaf=../left
both
package ../tool leaf -
package ../right right right leaf=../tool
both
package ../right right right leaf=/absent/leaf
both
note 'Sources that do not compile still have a plan'
package ../right right right leaf=../leaf
file ../leaf/src/word.mkt 'this is not Makoto source'
run plan
json why leaf
cp "$tests/lean.lock" Kamotsu.lock
run plan
json plan
run plan --release
run plan --release --locked
json plan --release --locked --native-proofs
echo 'other = 1' >> Kamotsu.lock
run plan
run plan --release --locked
rm -f Kamotsu.lock
tree ..
cd ../leaf
note 'Files of a package'
rm -f src/word.mkt
run plan
ln -s ../Kamotsu.toml src/word.mkt
run plan
rm -f src/word.mkt
mkdir src/word.mkt
run plan
rmdir src/word.mkt
printf '\377\n' > src/word.mkt
run plan
file src/word.mkt ''
file src/word.spec.mkt ''
file src/other.mkt ''
file src/a/b.mkt ''
file src/other.spec.mkt ''
file src/notes.txt text
file proofs/word/x.proof ukehi_auto
file proofs/none/x.proof ukehi_auto
run plan
rm -f src/other.mkt
run plan
rm -f src/other.spec.mkt src/a/b.mkt
run plan
rm -f proofs/none/x.proof
run plan
json plan
note 'Manifests'
cp Kamotsu.toml ../good.toml
try() { # FROM TO
    cp ../good.toml Kamotsu.toml
    edit Kamotsu.toml "$1" "$2"
    run plan
}
try 'name = "leaf"' 'name = "9a"'
try 'name = "leaf"' 'name = 1'
try 'name = "leaf"' ''
try 'name = "leaf"' 'name = "leaf"
name = "other"'
try 'version = "0.1.0"' 'version = "0.1"'
try '2027' '2026'
try '"0.1.0"' '"0.3.0"'
try 'makoto = "0.1.0"' 'makoto = "0.3.0"'
try 'makoto = "0.1.0"' ''
try 'makoto-linear/3' 'makoto-linear/9'
try 'makoto-linear/3' 'saniwa/0.1'
try 'modules = ["word"]' 'modules = []'
try 'modules = ["word"]' 'modules = ["word", "word"]'
try 'modules = ["word"]' 'modules = ["word", "none"]'
try 'modules = ["word"]' 'modules = ["../word"]'
try '[library]' '[unknown]
x = 1
[library]'
try '[library]' '[capabilities]
io = "yes"
[library]'
try '[library]' '[capabilities]
io = true
fly = true
[library]'
try '[library]' '[verification]
functional_correctness = "none"
[library]'
try '[library]' '[dependencies]
a = "1.0"
[library]'
try '[library]' '[dependencies]
a = { path = "../a", version = "^1" }
[library]'
try '[library]' '[dependencies]
a = { registry = "example" }
[library]'
try '[library]' '[dependencies]
a = { registry = "example", version = "what" }
[library]'
try '[library]' '[library'
try 'name' 'na	me'
cp ../good.toml Kamotsu.toml
note 'Policies'
policy() { file Kotowari.toml "$1"; run plan; }
policy '[specification]
positive_examples = 0'
policy '[specification]
positive_examples = -1'
policy '[specification]
other = 1'
policy '[capabilities]
io = true'
policy 'text'
rm -f Kotowari.toml
mv Kamotsu.toml ../moved.toml
run plan
json why leaf
mkdir Kamotsu.toml
run plan
rmdir Kamotsu.toml
ln -s ../moved.toml Kamotsu.toml
run plan
