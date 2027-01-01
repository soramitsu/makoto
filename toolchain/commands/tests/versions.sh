# Which versions an index gives: ranges and paths that meet at one package,
# candidates that do not fit, and updates of one or several names. The cases
# are those of the Rust registry tests (resolution, joint, ranges) at revision
# 48cecfbf.
# shellcheck disable=SC2046
. "$tests/lib.sh"
. "$tests/orders.sh"
# With two producers a release names the goals in the order they finish.
export KAMOTSU_JOBS=1

begin unbound 'A path to a package without a range needs a pin'
put root 1.0.0 bridge@^1 other@^1
put bridge 1.0.0 leaf=../leaf
put other 1.0.0 leaf=../leaf
put leaf 1.0.0
put leaf 2.0.0
mv up/leaf up/unavailable
cd control
offer root-1.0.0 bridge-1.0.0 other-1.0.0 leaf-1.0.0
fetch
offer root-1.0.0 bridge-1.0.0 other-1.0.0 leaf-1.0.0 leaf-2.0.0
fetch
mv ../up/other ../up/missing-other
fetch
tree .

begin yanked 'A pinned path keeps its version after it was withdrawn'
put root 1.0.0 leaf=../leaf
put leaf 1.0.0
put leaf 2.0.0
offer root-1.0.0 leaf-1.0.0 leaf-2.0.0
cd control
fetch --pin leaf=1.0.0 --pin root=1.0.0
show $lock
keep
json fetch
kept
json plan
json why leaf
echo 'yanked = true' >> "$pins/leaf-1.0.0"
put leaf 3.0.0
offer root-1.0.0 leaf-1.0.0 leaf-2.0.0 leaf-3.0.0
fetch
update root --preview
update leaf --preview
fetch --pin leaf=2.0.0
fetch --pin unused=1.0.0
kept
update leaf --preview --pin leaf=2.0.0
json update $(reviewed $index) leaf --pin leaf=2.0.0 --apply "$(member proposal_digest)"
json fetch

begin root 'The range of another package does not bind a path, and that of the root does'
put root 1.0.0 bridge@^1 zed@^1
put root 1.1.0 bridge@^1 zed@^1 leaf@^1
put bridge 1.0.0 leaf=../leaf
put zed 1.0.0 'leaf@*'
put leaf 1.0.0
put leaf 2.0.0
put orphan 1.0.0
offer root-1.0.0 bridge-1.0.0 zed-1.0.0 leaf-1.0.0 leaf-2.0.0
cd control
fetch
offer root-1.0.0 bridge-1.0.0 zed-1.0.0 leaf-1.0.0 leaf-2.0.0 root-1.1.0 orphan-1.0.0
for pin in leaf=2.0.0 leaf=9.0.0 orphan=1.0.0; do fetch --pin root=1.1.0 --pin $pin; done
tree .
fetch

begin newest 'An update does not avoid a path of the newest release'
put root 1.0.0 'a@*'
put a 1.0.0
put a 2.0.0 leaf=../leaf
put leaf 1.0.0
offer root-1.0.0 a-1.0.0
cd control
fetch
keep
offer root-1.0.0 a-1.0.0 a-2.0.0 leaf-1.0.0
update a --preview
kept

begin toolchain 'Releases for another toolchain are bypassed'
put root 1.0.0 leaf@^1
language=2.0.0
put leaf 1.2.0
language=3.0.0
put leaf 1.1.0
language=
put leaf 1.0.0
offer root-1.0.0 leaf-1.2.0 leaf-1.1.0
cd control
fetch
tree .
offer root-1.0.0 leaf-1.2.0 leaf-1.1.0 leaf-1.0.0
fetch
run update leaf --preview $(reviewed $index)
update leaf --preview
named v3
rm -f $lock
run fetch $(reviewed $index) --root root --version ^1

begin module 'Two libraries with one module'
put root 1.0.0 'client@*' 'shared@*'
put client 1.0.0
publish client 2.0.0 shared
put shared 1.0.0
offer root-1.0.0 client-2.0.0 shared-1.0.0
cd control
fetch
offer root-1.0.0 client-2.0.0 shared-1.0.0 client-1.0.0
fetch

begin program 'A library with a module of the program'
publish root 1.0.0 - 'client@*'
file up/root/src/main.mkt 'mod local;
fn main() {}'
file up/root/src/local.mkt '// local'
commit root 1.0.0
put client 1.0.0
publish client 2.0.0 local
offer root-1.0.0 client-2.0.0
cd control
fetch
offer root-1.0.0 client-2.0.0 client-1.0.0
fetch

begin wrong 'Bytes that differ from the index stop the search'
put root 1.0.0 'leaf@*'
put leaf 1.0.0
put leaf 2.0.0
amend leaf-2.0.0 sha256 "$(printf '%064d' 0)"
offer root-1.0.0 leaf-2.0.0 leaf-1.0.0
cd control
fetch
tree .

begin late 'A path that a later package adds to a range'
put root 1.0.0 'a@*' 'b@*'
put a 1.0.0 leaf@^1
put b 1.0.0 'zed@*'
put leaf 1.0.0
put zed 1.0.0 leaf=../leaf
offer root-1.0.0 a-1.0.0 b-1.0.0 leaf-1.0.0 zed-1.0.0
cd control
fetch

begin missing 'A candidate whose commit is not here'
put root 1.0.0 'leaf@*'
put leaf 1.0.0
language=3.0.0
put leaf 3.0.0
language=
cp -R up/leaf offline
put leaf 2.0.0
mv up/leaf with-newest
mv offline up/leaf
offer root-1.0.0 leaf-2.0.0 leaf-1.0.0
cd control
fetch
offer root-1.0.0 leaf-2.0.0 leaf-1.0.0 leaf-3.0.0
fetch
tree .
fetch --pin leaf=1.0.0

begin binary 'A program is no dependency'
put root 1.0.0 'leaf@*'
put leaf 1.0.0
publish leaf 2.0.0 -
offer root-1.0.0 leaf-2.0.0 leaf-1.0.0
cd control
fetch

begin lower 'An update to a lower version'
put root 1.0.0 leaf@^1
put leaf 1.9.0
put leaf 1.10.0
offer root-1.0.0 leaf-1.9.0 leaf-1.10.0
cd control
fetch
update leaf --preview --pin leaf=1.9.0
run update leaf --preview --pin leaf=1.9.0 $(reviewed $index)

begin cold 'A refused update acquires only what it reached'
put root 1.0.0 'a@*'
put a 1.0.0 'heavy@*'
put heavy 1.0.0
put a 2.0.0 leaf=../leaf
put leaf 1.0.0
offer root-1.0.0 a-1.0.0 heavy-1.0.0
cd control
fetch
keep
mv objects saved
offer root-1.0.0 a-1.0.0 heavy-1.0.0 a-2.0.0 leaf-1.0.0
json update a --preview $(reviewed $index)
kept
for pin in root-1.0.0 a-1.0.0 heavy-1.0.0 a-2.0.0 leaf-1.0.0; do
    if [ -d "objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/$pin")" ]; then note "$pin is there"; else note "$pin is not there"; fi
done

begin joint 'Two packages that move only together'
put root 1.0.0 'a@*' 'b@*' 'c@*'
put a 1.0.0 b@^1
put b 1.0.0
put c 1.0.0
offer root-1.0.0 a-1.0.0 b-1.0.0 c-1.0.0
cd control
fetch
cp -R . ../stale
keep
put a 2.0.0 b@^2
put b 2.0.0
put c 1.1.0
offer root-1.0.0 a-1.0.0 b-1.0.0 c-1.0.0 a-2.0.0 b-2.0.0 c-1.1.0
for name in a b; do
    update $name --preview
    update $name --apply $none
    run update $name $(reviewed $index) --preview
done
kept
update a b --preview
proposal=$(member proposal_digest)
update b a --preview
run update b a $(reviewed $index) --preview
json update a b $(reviewed $index) --apply "$proposal"
json fetch
cd ../stale
update c --preview
json update c $(reviewed $index) --apply "$(member proposal_digest)"
keep
update a b --apply "$proposal"
kept

begin partial 'An update that takes a release between, and one that is kept'
put root 1.0.0 'a@*' 'b@*' 'e@*'
put a 1.0.0 b@^1
put b 1.0.0
put e 1.0.0
offer root-1.0.0 a-1.0.0 b-1.0.0 e-1.0.0
cd control
fetch
put a 1.5.0 b@^1
put a 2.0.0 b@^2
put b 2.0.0
language=9.0.0
put e 2.0.0
language=
offer root-1.0.0 a-1.0.0 b-1.0.0 e-1.0.0 a-1.5.0 a-2.0.0 b-2.0.0 e-2.0.0
update a --preview
update a e --preview
run update e a $(reviewed $index) --preview

begin targets 'Names that are repeated, unknown or no longer reached'
put root 1.0.0 'a@*'
put a 1.0.0 'x@*'
put x 1.0.0
offer root-1.0.0 a-1.0.0 x-1.0.0
cd control
fetch
keep
put a 2.0.0
offer root-1.0.0 a-1.0.0 x-1.0.0 a-2.0.0
update a a --preview
update a elsewhere --preview
update a x --preview
update a --preview
kept

begin path 'A path that is updated together with a range'
put root 1.0.0 'a@*' 'b@*'
put a 1.0.0 leaf=../leaf
put b 1.0.0 leaf@^1
put leaf 1.0.0
offer root-1.0.0 a-1.0.0 b-1.0.0 leaf-1.0.0
cd control
fetch --pin leaf=1.0.0
keep
put b 2.0.0 leaf@^2
put leaf 2.0.0
offer root-1.0.0 a-1.0.0 b-1.0.0 leaf-1.0.0 b-2.0.0 leaf-2.0.0
update leaf b --preview
kept
update leaf b --preview --pin leaf=2.0.0
json update b leaf $(reviewed $index) --pin leaf=2.0.0 --apply "$(member proposal_digest)"
json fetch

begin snapshot 'A new index alone is a change'
put root 1.0.0 leaf@^1
put leaf 1.0.0
offer root-1.0.0 leaf-1.0.0
cd control
fetch
keep
update leaf --preview
run update leaf $(reviewed $index) --preview
put orphan 1.0.0
offer root-1.0.0 leaf-1.0.0 orphan-1.0.0
update leaf --preview
proposal=$(member proposal_digest)
named v3
named v1
former=$named
run update leaf $(reviewed $index) --preview
update leaf --apply "$former"
kept
json update leaf $(reviewed $index) --apply "$proposal"
kept
json fetch

begin swap 'Exact pins whose modules change hands'
put root 1.0.0 a=../a b=../b c=../c
publish a 1.0.0 m
publish b 1.0.0 n
put c 1.0.0
catalog up/sources.toml root-1.0.0 a-1.0.0 b-1.0.0 c-1.0.0
cd control
json fetch --catalog ../up/sources.toml --root root
keep
publish a 1.0.0 n
publish b 1.0.0 m
file ../up/c/README 'a newer commit'
commit c 1.0.0
catalog ../up/sources.toml root-1.0.0 a-1.0.0 b-1.0.0 c-1.0.0
json update a --preview --catalog ../up/sources.toml
json update b --preview --catalog ../up/sources.toml
kept
json update b a --preview --catalog ../up/sources.toml
json update a b --catalog ../up/sources.toml --apply "$(member proposal_digest)"
json fetch

begin dropped 'An exact pin that is no longer reached'
put root 1.0.0 a=../a
put a 1.0.0 x=../x
put x 1.0.0
catalog up/sources.toml root-1.0.0 a-1.0.0 x-1.0.0
cd control
json fetch --catalog ../up/sources.toml --root root
keep
put a 1.0.0
catalog ../up/sources.toml root-1.0.0 a-1.0.0 x-1.0.0
json update a x --preview --catalog ../up/sources.toml
json update x a --apply $none --catalog ../up/sources.toml
json update a --preview --catalog ../up/sources.toml
kept

begin registries 'Two registries for one package'
put root 1.0.0 'p@*' 'q@*'
put leaf 1.0.0
put p 1.0.0 leaf@^1
put q 1.0.0 leaf@^1
cd control
registry=away
put p 1.0.1 leaf@^1
put q 1.0.1 leaf@^1
put q 2.0.0 leaf@^1
registry=
offer root-1.0.0 p-1.0.0 q-1.0.1 leaf-1.0.0
fetch
offer root-1.0.0 q-1.0.0 p-1.0.1 leaf-1.0.0
fetch
tree .
offer root-1.0.0 p-1.0.0 q-1.0.0 leaf-1.0.0 q-2.0.0
fetch
rm -f $lock
offer root-1.0.0 p-1.0.0 q-1.0.0 leaf-1.0.0
fetch
offer root-1.0.0 p-1.0.0 q-1.0.0 leaf-1.0.0 q-2.0.0
update q --preview

begin diamond 'Two ranges that meet at one package'
put root 1.0.0 'left@*' right@^1
put left 2.0.0 leaf@^2
put right 1.0.0 'leaf@>=1.2, <2'
for number in 1.2.0 1.10.0 2.0.0; do
    put leaf $number
    file up/leaf/src/leaf.mkt 'pub fn value() -> u8 { 12 }'
    file up/leaf/src/leaf.spec.mkt 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
    commit leaf $number
done
offer root-1.0.0 left-2.0.0 right-1.0.0 leaf-1.2.0 leaf-1.10.0 leaf-2.0.0
cd control
fetch
tree .
put left 1.0.0 leaf@^1
offer root-1.0.0 left-2.0.0 right-1.0.0 leaf-1.2.0 leaf-1.10.0 leaf-2.0.0 left-1.0.0
both fetch --index $index --expect-index $none --root root --version ^1
fetch
selected=$(member source_lock)
show $lock
json plan --release
json why leaf --all-paths
rm -rf ../up
json bundle export ../movable
json build --release --unreviewed
mkdir ../empty ../published
cp -R target/release/. ../published
cd ../empty
rm -rf ../control
json bundle verify ../movable --expect-source-lock "$selected"
json verify --unreviewed ../published/root.ofuda ../published/root --expect-source-lock "$selected"
edit ../movable/$lock '>=1.2, <2' '>=1.0, <2'
json bundle verify ../movable

begin targeted 'An update keeps the versions of the others'
put root 1.0.0 leaf@^1 stable@^1
put leaf 1.2.0
put stable 1.0.0
offer root-1.0.0 leaf-1.2.0 stable-1.0.0
cd control
fetch
keep
put stable 1.1.0
put leaf 1.10.0
offer root-1.0.0 leaf-1.2.0 stable-1.0.0 stable-1.1.0 leaf-1.10.0
update leaf --preview
proposal=$(member proposal_digest)
kept
update stable --preview
json update stable $(reviewed $index) --apply "$(member proposal_digest)"
keep
json update leaf $(reviewed $index) --apply "$proposal"
kept
update leaf --preview
json update leaf $(reviewed $index) --apply "$(member proposal_digest)"
json fetch
