# `generate`.
. "$tests/lib.sh"
profile=makoto-linear/3
copier copy.wasm
copier parent.wasm 2e2e2f73656e74696e656c
generator() { # DIRECTORY TOOL INPUT OUTPUT
    package "$1" "$(basename "$1")" out
    rm -f "$1/src/out.mkt"
    rmdir "$1/src"
    mkdir -p "$1/tools"
    cp "$2" "$1/tools/copy.wasm"
    file "$1/$3" 'pub fn answer() -> u8 { 42 }'
    recipe "$1" tools/copy.wasm "$3" "$4" >> "$1/Kamotsu.toml"
}
generator good copy.wasm input.txt src/out.mkt
cd good
run plan
run generate --check
run generate --inputs-digest
json generate --inputs-digest
run generate
show src/out.mkt
json generate
json generate --check
run generate --check
json plan
echo changed >> src/out.mkt
run generate --check
json generate --check
show src/out.mkt
json generate
note 'Pins'
echo changed > input.txt
run generate
run generate --check
run generate --inputs-digest
json plan
file input.txt 'pub fn answer() -> u8 { 42 }'
echo changed > tools/copy.wasm
run generate
run generate --inputs-digest
rm -f input.txt
run generate
run generate --inputs-digest
run plan
cd ..
note 'Undeclared files'
generator reads copy.wasm allowed.txt src/out.mkt
file reads/input.txt private
run --package reads generate
generator writes copy.wasm input.txt src/allowed.mkt
file writes/src/allowed.mkt allowed
file writes/src/out.mkt other
run --package writes generate
json --package writes generate
show writes/src/allowed.mkt
show writes/src/out.mkt
file sentinel original
generator above parent.wasm input.txt src/out.mkt
run --package above generate
show sentinel
tree above
note 'Links'
generator linked copy.wasm input.txt src/out.mkt
mkdir outside
file outside/out.mkt original
ln -s ../outside linked/src
run --package linked generate
rm -f linked/src
mkdir linked/src
ln -s ../../outside/out.mkt linked/src/out.mkt
run --package linked generate
rm -f linked/src/out.mkt
ln outside/out.mkt linked/src/out.mkt
run --package linked generate
show linked/src/out.mkt
show outside/out.mkt
note 'Declarations'
declare() { # FROM TO
    generator "declared" copy.wasm input.txt src/out.mkt
    edit declared/Kamotsu.toml "$1" "$2"
    run --package declared generate
}
declare 'tools/copy.wasm"' '../copy.wasm"'
declare 'outputs = ["src/out.mkt"]' 'outputs = []'
declare 'outputs = ["src/out.mkt"]' 'outputs = ["src/out.mkt", "src/out.mkt"]'
declare 'outputs = ["src/out.mkt"]' 'outputs = ["src/out.mkt", "src/more.mkt"]'
declare 'outputs = ["src/out.mkt"]' 'outputs = ["Kamotsu.toml"]'
declare 'outputs = ["src/out.mkt"]' 'outputs = ["input.txt"]'
declare 'outputs = ["src/out.mkt"]' 'outputs = ["target/out.mkt"]'
declare 'inputs = ["input.txt"]' 'inputs = []'
declare 'inputs = ["input.txt"]' 'inputs = ["input.txt", "absent.txt"]'
declare 'tool_sha256 = "' 'tool_sha256 = "0'
declare 'inputs_sha256 = "' 'other = "'
echo 'not wasm' > text.wasm
generator broken text.wasm input.txt src/out.mkt
run --package broken generate
json --package broken generate
run --package broken plan
note 'A package without a generator, and a dependency with one'
package plain plain plain
run --package plain generate
json --package plain generate --check
run --package plain generate --inputs-digest
generator lib copy.wasm input.txt src/out.mkt
package user user user lib=../lib
run --package user generate
run --package user plan
json --package lib generate
json --package user plan
run --package user generate
