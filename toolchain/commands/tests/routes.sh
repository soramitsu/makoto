# Registry and path requests that meet, replacements beside a lock, and
# generators in roots that have one.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3
index=$repos/index.toml
project() { # NAME, DEPENDENCIES OF THE APP, DEPENDENCIES OF ../local
    mkdir "$work/$1"
    cd "$work/$1"
    # The dependencies are words without blanks.
    # shellcheck disable=SC2086
    { package app app app $2; package local local local $3; }
    cd app
}
fetch() { json fetch $(reviewed "$index") "$@"; }
publish leaf 1.0.0 leaf
publish leaf 1.1.0 local

note 'One name with an editable and a registry source'
publish local 1.0.0 other
publish parent 1.0.0 parent local@^1
index "$index" parent-1.0.0 local-1.0.0
project conflict 'local=../local parent@*' ''
run fetch $(reviewed "$index")
fetch
tree .
note 'One name from two registries'
package ../app app app local=../local leaf@^1
registry=other
package ../local local local 'leaf@~2'
registry=
run fetch $(reviewed "$index")
fetch

note 'The lock of a dependency selects nothing, and paths alone need no lock'
index "$index" leaf-1.0.0
project nested local=../local leaf@^1
run --package ../local fetch $(reviewed "$index")
run plan
package ../local local local
run plan
run check
run fetch $(reviewed "$index")
tree ..

note 'A newest version that cannot be read, or that owns a module of the root'
project candidates 'local=../local leaf@^1' ''
for field in revision sha256; do
    old=$(sed -n "s/^$field = \"\\(.*\\)\"/\\1/p" "$pins/leaf-1.1.0")
    index "$index" leaf-1.0.0 leaf-1.1.0
    edit "$index" "$old" "$(printf "%0${#old}d" 0)"
    run fetch $(reviewed "$index")
done
tree .
index "$index" leaf-1.1.0 leaf-1.0.0
fetch
rm -f Kamotsu.sources.lock
package . app - leaf@^1
file src/main.mkt 'mod local;
fn main() {}'
file src/local.mkt ''
rm -f src/app.mkt
fetch

note 'A path in a pinned release needs a range of the root or a pin'
publish parent 1.0.1 parent leaf=../leaf
index "$index" parent-1.0.1 leaf-1.0.0
project bindings 'local=../local parent@*' ''
run fetch $(reviewed "$index")
package ../local local local leaf@^1
run fetch $(reviewed "$index")
fetch --pin leaf=1.0.0
run check
json plan
rm -f Kamotsu.sources.lock
package . app app local=../local parent@* leaf@^1
fetch
run check
run plan

note 'Replacements'
publish parent 1.0.2 parent leaf@^1
index "$index" parent-1.0.2 leaf-1.0.0
project replaced 'local=../local parent@~1.0.0 utility=../utility' parent@^1
package ../utility utility utility
version=1.0.0
package ../parent parent parent
package ../leaf leaf leaf
version=
run fetch $(reviewed "$index")
mv "$repos" ../hidden
replace=parent=../parent
json plan
run plan --replace $replace
json plan --replace $replace
run plan --replace $replace --replace leaf=../leaf
version=1.0.0
for dep in leaf@^1 leaf=../leaf utility=../utility; do
    package ../parent parent parent $dep
    json plan --replace $replace
    run check --replace $replace
done
package ../parent parent parent leaf@^1
json plan --replace $replace --replace leaf=../leaf
run plan --replace $replace --replace leaf=../leaf
json why leaf --replace $replace
registry=other
package ../parent parent parent leaf@^1
registry=
run plan --replace $replace
for dep in leaf@~1 unknown@^1 leaf=../wrong utility=../local; do
    package ../parent parent parent $dep
    run plan --replace $replace
done
version=1.1.0
package ../parent parent parent
version=
run plan --replace $replace
run fetch --replace $replace
run update leaf --preview --replace $replace
run bundle export out --replace $replace
run plan --workspace --replace $replace
run build --release --unreviewed --replace $replace
run prove --replace $replace
run generate --replace $replace
mv ../hidden "$repos"

note 'Files of the lock are no packages'
index "$index" leaf-1.0.0
project reserved 'local=../local leaf@^1' ''
run fetch $(reviewed "$index")
object=objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.0.0")
ln -s "$object" alias
run plan --replace leaf=alias
run plan --replace leaf="$object"
chmod a+x "$object/README"
run plan
run why leaf
chmod a-x "$object/README"
file "$object/more" more
run plan
rm -f "$object/more"
run plan
rm -f Kamotsu.sources.lock
package . app app local=../local leaf=src/../alias
run fetch $(reviewed "$index")
tree .

note 'A lock beside the manifest of a pinned root'
mkdir ../pinned
cd ../pinned
run fetch $(reviewed "$index") --root leaf --version ^1
show Kamotsu.sources.lock
package . leaf leaf
run plan
run fetch
run fetch $(reviewed "$index")

note 'A generator in an editable root'
project generator 'local=../local leaf@^1' ''
rm -f src/app.mkt
rmdir src
copier copy.wasm
file input.txt '// generated'
declare() { # TOOL INPUT
    package . app out local=../local leaf@^1
    rm -f src/out.mkt
    rmdir src
    recipe . "$1" "$2" src/out.mkt >> Kamotsu.toml
}
declare copy.wasm input.txt
file proofs/undeclared/thing.proof ukehi_auto
run fetch $(reviewed "$index")
rm -f proofs/undeclared/thing.proof
rmdir proofs/undeclared proofs
fetch
json fetch
run plan
run generate --inputs-digest
json generate
show src/out.mkt
run plan
run check
edit Kamotsu.toml '["out"]' '["out", "absent"]'
run plan
run check
run fetch
run fetch $(reviewed "$index")
rm -f src/out.mkt
for input in Kamotsu.sources.lock "$object/README"; do
    mkdir -p src
    declare copy.wasm "$input"
    run generate --inputs-digest
    run generate
    run plan
done
mkdir src
declare "$object/README" input.txt
run plan
run generate
ln -s Kamotsu.sources.lock source.txt
mkdir src
declare copy.wasm source.txt
run generate --inputs-digest
run generate
tree .

note 'The output of a generator owns its module before it exists'
publish leaf 1.2.0 out
index "$index" leaf-1.0.0 leaf-1.2.0
project owner 'local=../local leaf@^1' ''
rm -f src/app.mkt
package . app - local=../local leaf@^1
file src/main.mkt 'mod out;
fn main() {}'
copier copy.wasm
file input.txt '// generated'
recipe . copy.wasm input.txt src/out.mkt >> Kamotsu.toml
fetch
run plan
run generate
run plan
run check

note 'A generator in a pinned dependency'
repository maker
copier "$repos/maker/copy.wasm"
package "$repos/maker" maker out
printf 'pub fn value() -> u8 { 11 }\n' > "$repos/maker/src/out.mkt"
printf 'pub fn value() -> u8 { 12 }\n' > "$repos/maker/input.txt"
recipe "$repos/maker" copy.wasm input.txt src/out.mkt >> "$repos/maker/Kamotsu.toml"
commit maker 0.1.0
publish user 1.0.0 user maker=../maker
catalog "$repos/catalog.toml" user-1.0.0 maker-0.1.0
run --package "$repos/user" plan
run --package "$repos/user" generate --check
mkdir "$work/made"
cd "$work/made"
run fetch --catalog "$repos/catalog.toml" --root user
run plan
json plan
run generate
run generate --check
run generate --inputs-digest
run why maker
run bundle export ../made-bundle
tree ../made-bundle

note 'A cached object under a commit that does not exist'
edit "$repos/catalog.toml" "$(sed -n 's/^revision = "\(.*\)"/\1/p' "$pins/maker-0.1.0")" "$(printf '%040d' 1)"
run fetch --catalog "$repos/catalog.toml" --root user
run fetch --catalog "$repos/catalog.toml"
run update maker --catalog "$repos/catalog.toml" --preview
mv objects ../objects
run fetch
run update maker --catalog "$repos/catalog.toml" --preview
catalog "$repos/catalog.toml" user-1.0.0 maker-0.1.0
run update maker --catalog "$repos/catalog.toml" --preview
tree .
