# Builds and releases of workspaces, pinned roots and replacements, and what
# they record. The packages are those of the Rust tests for plans, histories,
# updates, replacements and approvals at revision 48cecfbf.
# shellcheck disable=SC2046,SC2086
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
release='build --release --unreviewed'
# A directory with its own repositories.
begin() {
    cd "$work"
    mkdir "$1"
    cd "$1"
    repos=$work/$1/repos pins=$work/$1/pins
    note "$2"
}
word() { # DIRECTORY NAME
    package "$1" "$2" "$2"
    file "$1/src/$2.spec.mkt" 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
}
# A module without items, which no specification policy refuses.
plain() { file "$1/src/$2.mkt" "// $2"; }
members() { printf '[workspace]\nmembers = [%s]\n' "$1" > Kamotsu.workspace.toml; }
absent() { for path do if [ -e "$path" ]; then note "there is $path"; else note "no $path"; fi; done; }

begin workspace 'Every member is built by itself'
for pair in 'first left' 'second right'; do
    set -- $pair
    package "$2" words words
    file "$2/src/words.mkt" "// $2"
    package "$1" "$1" "$1" "words=../$2"
    plain "$1" "$1"
done
members '"first", "second"'
json plan --workspace
json build --workspace
for name in first second; do json --package "$name" why --rebuild check; done
absent Kamotsu.lock target
json plan --workspace --release
run $release --workspace
for name in first second; do
    json --package "$name" why --rebuild publish
    absent "$name/Kamotsu.lock" "$name/target/release/$name.ofuda"
done
absent Kamotsu.lock target
file right/src/words.mkt '// another implementation'
json plan --workspace
run build --workspace --member missing
members '"missing", "second"'
run build --workspace
members '"second", "./second"'
run build --workspace
members '"first", "second"'
file first/src/first.mkt 'broken ! source'
json build --workspace
run check --workspace

begin pinned 'A pinned root and an editable one in a workspace'
publish root 1.0.0 root
plain repos/root root
commit root 1.0.0
catalog repos/sources.toml root-1.0.0
mkdir control
json --package control fetch --catalog repos/sources.toml --root root
package root root root
file root/src/root.mkt '// editable copy'
members '"control", "root"'
json plan --workspace
json plan --workspace --member control
json build --workspace
for name in control root; do json --package "$name" why --rebuild check; done

begin cache 'What a cold build, a warm one and one without its cache record'
word . word
export KAMOTSU_EVIDENCE_CACHE="$work/cache/store"
run why --rebuild replay
run why --rebuild mystery
absent target
run $release
json why --rebuild replay
cp -p src/word.mkt ../first
touch -t 203001010000 src/word.mkt
run $release
json why --rebuild replay
json why --rebuild search
note 'An edit that keeps the time of the file'
echo >> src/word.mkt
touch -r ../first src/word.mkt
json why --rebuild check
run $release
json why --rebuild replay
rm -rf "${work:?}/cache/store"
run $release
json why --rebuild search
file src/word.mkt 'this line cannot compile'
run $release
json why --rebuild check
json why --rebuild replay
word . word
echo >> src/word.mkt
run $release
json why --rebuild check
export KAMOTSU_EVIDENCE_CACHE=off

begin modes 'The modes of a release, whatever the umask is'
for mask in 022 077 027; do
    mkdir "$mask"
    word "$mask" word
    (umask "$mask"; cd "$mask"; "$tool" $release > /dev/null 2>&1) || note "umask $mask: a release failed"
    (cd "$mask/target/release/" && find . -type d ! -perm 755 -o -type f ! -perm 644 | LC_ALL=C sort) > odd
    show odd
    # The name of the published directory has the toolchain in it.
    name=$(basename "$(readlink "$mask/target/release")")
    first=${first:-$name}
    if [ "$name" = "$first" ]; then name='the same directory'; fi
    note "umask $mask: $name, $(find "$mask/target/release/" ! -name . -print | wc -l | tr -d ' ') names," \
        "Kamotsu.lock $(find "$mask/Kamotsu.lock" -perm 644 -print | wc -l | tr -d ' ') $(find "$mask/Kamotsu.lock" -perm 600 -print | wc -l | tr -d ' ') $(find "$mask/Kamotsu.lock" -perm 640 -print | wc -l | tr -d ' ')"
done
tree 022/target/release/

begin relocated 'A release and a source bundle that moved away from their sources'
publish leaf 1.0.0 leaf
word repos/leaf leaf
edit repos/leaf/Kamotsu.toml 'version = "0.1.0"' 'version = "1.0.0"'
commit leaf 1.0.0
publish root 1.0.0 root leaf=../leaf
plain repos/root root
commit root 1.0.0
catalog repos/sources.toml root-1.0.0 leaf-1.0.0
mkdir control verifier
cd control
json fetch --catalog ../repos/sources.toml --root root
lock=$(member source_lock)
json bundle export ../export
run bundle export ../export
json $release
json $release --locked
object=objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.0.0")
note 'Published bytes that were changed'
generation=$(readlink target/release)
chmod u+w "target/release/root.sources/$object/README"
echo 'corrupted after publication' > "target/release/root.sources/$object/README"
json $release --locked
run $release --locked
show "target/release/root.sources/$object/README"
chmod -R u+w "target/$generation"
rm -rf "${work:?}/relocated/control/target/${generation:?}"
run $release --locked
show "target/release/root.sources/$object/README"
note 'The repositories and the project are gone'
cp -R "target/$generation" ../moved
cd ..
mv control control.gone
mv repos repos.gone
mv export sources
cd verifier
for path in ../sources ../moved/root.sources; do json bundle verify "$path" --expect-source-lock "$lock"; done
json verify --unreviewed ../moved/root.ofuda ../moved/root --expect-source-lock "$lock"
json verify --unreviewed ../moved/root.ofuda ../moved/root --expect-source-lock "sha256:$(printf '%064d' 0)"
chmod u+w "../moved/root.sources/$object/README"
echo 'modified upstream metadata' > "../moved/root.sources/$object/README"
json verify --unreviewed ../moved/root.ofuda ../moved/root --expect-source-lock "$lock"
run bundle verify ../moved/root.sources
json bundle verify ../sources --expect-source-lock "$lock"

begin generated 'A dependency that is generated, in a release'
publish out 1.0.0 out
word repos/out out
edit repos/out/Kamotsu.toml 'version = "0.1.0"' 'version = "1.0.0"'
cp repos/out/src/out.mkt repos/out/input.txt
copier repos/out/copy.wasm
recipe repos/out copy.wasm input.txt src/out.mkt >> repos/out/Kamotsu.toml
file repos/out/src/out.mkt 'pub fn value() -> u8 { 11 }'
publish consumer 1.0.0 consumer out=../out
plain repos/consumer consumer
commit consumer 1.0.0
for words in check "$release"; do run --package repos/consumer $words; done
show repos/out/src/out.mkt
absent repos/consumer/target/release
run --package repos/out generate
show repos/out/src/out.mkt
run --package repos/consumer check
commit out 1.0.0
catalog repos/sources.toml consumer-1.0.0 out-1.0.0
mkdir control
cd control
json fetch --root consumer --catalog ../repos/sources.toml
lock=$(member source_lock)
json why out
mv ../repos ../gone
json $release
json $release --locked
cp -R "target/$(readlink target/release)" ../detached
cd ..
mv control control.gone
mkdir verifier
cd verifier
json verify --unreviewed ../detached/consumer.ofuda ../detached/consumer --expect-source-lock "$lock"

begin broken 'A generator that is no program, in a pinned dependency'
publish leaf 1.0.0 leaf
echo 'an invalid Wasm module' > repos/leaf/gen.wasm
echo a > repos/leaf/schema.txt
recipe repos/leaf gen.wasm schema.txt src/leaf.mkt >> repos/leaf/Kamotsu.toml
publish consumer 1.0.0 consumer leaf=../leaf
json --package repos/consumer plan --release
echo b > repos/leaf/schema.txt
json --package repos/consumer plan --release
publish leaf 1.0.0 leaf
echo 'an invalid Wasm module' > repos/leaf/gen.wasm
recipe repos/leaf gen.wasm schema.txt src/leaf.mkt >> repos/leaf/Kamotsu.toml
json --package repos/consumer plan --release
run --package repos/consumer check
commit leaf 1.0.0
catalog repos/sources.toml consumer-1.0.0 leaf-1.0.0
mkdir control
cd control
json fetch --root consumer --catalog ../repos/sources.toml
mv ../repos ../gone
json plan
run bundle export ../exported
run bundle verify ../exported

begin replaced 'Replacements in a pinned root'
publish leaf 1.2.0 leaf
word repos/leaf leaf
edit repos/leaf/Kamotsu.toml 'version = "0.1.0"' 'version = "1.2.0"'
commit leaf 1.2.0
publish left 1.0.0 left leaf@^1
publish right 1.0.0 right 'leaf@>=1.2, <2'
publish root 1.0.0 root 'left@*' right@^1
for name in left right root; do plain "repos/$name" "$name"; commit "$name" 1.0.0; done
index repos/index.toml root-1.0.0 left-1.0.0 right-1.0.0 leaf-1.2.0
mkdir control local
checkout() { # DIRECTORY NAME VERSION [DEPENDENCY ...]
    word "../local/$1" "$2"
    to=../local/$1 called=$2 version=$3
    shift 3
    package "$to" "$called" "$called" "$@"
    version=
}
cd control
run fetch --root root --version '^1' $(reviewed ../repos/index.toml)
json plan
checkout major leaf 2.0.0
run plan --replace leaf=../local/major
checkout minor leaf 1.5.0
echo '// a local edit' >> ../local/minor/src/leaf.mkt
json plan --replace leaf=../local/minor
checkout adds right 1.0.0 leaf@^1 extra@^1
checkout wants right 1.0.0 leaf@^2
checkout bar right 1.0.0 leaf=../bar
checkout nested right 1.0.0 leaf=../vendor/leaf
checkout above right 1.0.0 leaf=../../leaf
for name in adds wants bar nested above; do
    for words in plan check; do run $words --replace right=../local/$name; done
done
checkout sibling right 1.0.0 leaf=../leaf
json plan --replace right=../local/sibling
for pair in leaf=../local/none leaf=../local/sibling root=../local/minor stray=../local/minor; do run plan --replace "$pair"; done
note 'Builds with a replacement leave both locks alone'
run prove --native-proofs
cp Kamotsu.lock Kamotsu.sources.lock ..
same() { for name in Kamotsu.lock Kamotsu.sources.lock; do if cmp -s "$name" "../$name"; then note "$name is as before"; else note "$name changed"; fi; done; }
run build
run check --replace leaf=../local/minor
run build --replace leaf=../local/minor
same
json why --rebuild check
run build
json why --rebuild check
same
note 'A replacement that needs a second one'
package ../local/leaf wrong wrong
run plan --replace leaf=../local/leaf
rm -rf "${work:?}/replaced/local/leaf"
version=1.2.0
package ../local/leaf leaf leaf extra=../elsewhere
run plan --replace leaf=../local/leaf
package ../local/leaf leaf leaf extra=../extra
version=
package ../local/extra extra extra
run plan --replace leaf=../local/leaf
json plan --replace leaf=../local/leaf --replace extra=../local/extra
run why extra --replace leaf=../local/leaf --replace extra=../local/extra
version=1.2.0 package ../local/leaf leaf leaf
run plan --replace leaf=../local/leaf --replace extra=../local/extra
same

begin approved 'Approved plans proceed, and changed ones stop before any step'
diamond . app
for name in left right app; do plain "$name" "$name"; done
file leaf/src/word.spec.mkt 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
package alt leaf word
cd app
for words in "$release" prove 'update leaf --catalog sources.toml --preview' fetch 'bundle export out' 'why --rebuild check'; do
    run $words --replace leaf=../alt
done
absent Kamotsu.lock target
json plan
expected=$(approval check)
if [ "$expected" = "$(approval build)" ]; then note 'one approval for check and build'; fi
for words in check test build; do json $words --expect-plan "$expected"; done
file ../leaf/src/word.mkt 'pub fn value() -> u8 { 13 }'
json plan
json build --expect-plan "$expected"
for name in check goals search native; do json why --rebuild "$name"; done
json plan --release
released=$(approval 'build --release')
now=$(sed -n 's/.*"plan_digest":"\([^"]*\)".*/\1/p' "$log/$step.out")
run $release --expect-plan "$expected"
run check --expect-plan "$released"
run check --expect-plan "$now"
absent target/release
note 'A plan that reaches a generator which is no program'
cd ..
package gen gen gen
echo 'an invalid Wasm module' > gen/gen.wasm
echo a > gen/schema.txt
recipe gen gen.wasm schema.txt src/gen.mkt >> gen/Kamotsu.toml
package consumer consumer consumer gen=../gen
file consumer/src/consumer.mkt 'pub fn answer() -> u8 { 42 }'
cd consumer
json plan --emit ../consumer.json --for check
json plan
expected=$(approval check)
json check --expect-plan "$expected"
file src/consumer.mkt 'pub fn answer() -> u8 { 52 }'
for words in check test run build; do run $words --expect-plan "$expected"; done
json check --expect-plan "$expected" --plan-file ../consumer.json
note 'Plans that are incomplete'
cd ..
package broken broken broken missing=../missing
run --package broken check --expect-plan "$expected"
profile=saniwa/0.1
package lean lean lean
profile=makoto-linear/3
json --package lean check --expect-plan "$expected"
