# `fetch`, and the commands on the lock that it writes.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3
publish leaf 1.0.0 leaf
publish leaf 1.1.0 leaf
publish stable 1.0.0 stable
publish left 1.0.0 left leaf@^1
publish right 1.0.0 right 'leaf@>=1.0, <1.1' stable=../stable
publish root 1.0.0 root left@^1 right@^1
publish tree 1.0.0 tree leaf=../leaf
catalog repos/catalog.toml tree-1.0.0 leaf-1.0.0 stable-1.0.0
index repos/index.toml root-1.0.0 left-1.0.0 right-1.0.0 leaf-1.0.0 leaf-1.1.0 stable-1.0.0
note 'From a catalog of commits'
mkdir by_catalog
cd by_catalog
run fetch
json fetch --catalog ../repos/catalog.toml
run fetch --catalog ../repos/catalog.toml --root absent
run fetch --catalog ../repos/absent.toml --root tree
run fetch --catalog ../repos/catalog.toml --root tree --version ^1
run fetch --catalog ../repos/catalog.toml --root tree
show Kamotsu.sources.lock
tree .
run fetch
json fetch
json fetch --catalog ../repos/catalog.toml --root tree
json fetch --catalog ../repos/catalog.toml --root leaf
run plan
json plan
run why leaf
json why leaf
json bundle export ../bundle
note 'A lock whose repositories are gone, and objects that changed'
mv ../repos ../gone
run fetch
leaf=objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.0.0")
echo changed >> "$leaf/README"
run fetch
run plan
mv "$leaf" ../moved
run plan
run fetch
mv ../gone ../repos
run fetch
run fetch --catalog ../repos/catalog.toml
run plan
cd ..
note 'From an index'
mkdir by_index
cd by_index
index=../repos/index.toml
run fetch --index $index
run fetch --index $index --root root --version ^1
run fetch --index $index --root root --version ^1 --expect-index "sha256:$(printf '%064d' 0)"
run fetch $(reviewed $index)
run fetch $(reviewed $index) --root root
run fetch $(reviewed $index) --root root --version ^2
run fetch $(reviewed $index) --root absent --version ^1
run fetch $(reviewed $index) --root root --version what
run fetch $(reviewed $index) --root root --version ^1
show Kamotsu.sources.lock
run fetch $(reviewed $index) --root root --version ^1 --pin stable=2.0.0
run fetch $(reviewed $index) --root root --version ^1 --pin stable=1.0.0
show Kamotsu.sources.lock
json fetch $(reviewed $index)
json fetch $(reviewed $index) --root root --version ^1
run fetch $(reviewed $index) --root root --version ^1.0
run fetch $(reviewed $index) --root left --version ^1
json fetch
run plan
json plan
json why leaf --all-paths
tree .
note 'A later index, and exact versions'
publish leaf 1.0.5 leaf
publish left 1.0.1 left leaf@^1
later=../repos/later.toml
index $later root-1.0.0 left-1.0.0 left-1.0.1 right-1.0.0 leaf-1.0.0 leaf-1.0.5 leaf-1.1.0 stable-1.0.0
run fetch $(reviewed $later)
json fetch $(reviewed $later) --previous-index $index
show Kamotsu.sources.lock
run fetch $(reviewed $index) --previous-index $later
run fetch $(reviewed $later) --pin leaf=1.0.5
run fetch $(reviewed $later) --pin leaf=1.0.0
rm -f Kamotsu.sources.lock
run fetch $(reviewed $later) --previous-index $index --root root --version ^1
json fetch $(reviewed $later) --root root --version ^1 --pin stable=1.0.0
show Kamotsu.sources.lock
rm -f Kamotsu.sources.lock
json fetch $(reviewed $later) --root root --version ^1 --pin stable=1.0.0 --pin leaf=1.0.0
show Kamotsu.sources.lock
rm -f Kamotsu.sources.lock
run fetch $(reviewed $later) --root root --version ^1 --pin stable=1.0.0 --pin leaf=1.1.0
run fetch $(reviewed $later) --root root --version ^1 --pin stable=1.0.0 --pin leaf=3.0.0
json fetch $(reviewed $later) --root root --version ^1 --pin stable=1.0.0 --pin leaf=3.0.0
run fetch $(reviewed $later) --root root --version ^1 --pin stable=1.0.0 --pin other=3.0.0
tree .
cd ..
note 'A version whose bytes differ from the index, or whose commit does not exist'
mkdir wrong
cd wrong
wrong=../repos/wrong.toml
sed "s/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/stable-1.0.0")/$(printf '%064d' 7)/" $index > $wrong
run fetch $(reviewed $wrong) --root root --version ^1 --pin stable=1.0.0
sed "s/$(sed -n 's/^revision = "\(.*\)"/\1/p' "$pins/stable-1.0.0")/$(printf '%040d' 7)/" $index > $wrong
run fetch $(reviewed $wrong) --root root --version ^1 --pin stable=1.0.0
tree .
cd ..
note 'A working tree is no control directory'
run --package repos/tree fetch --catalog repos/catalog.toml --root tree
