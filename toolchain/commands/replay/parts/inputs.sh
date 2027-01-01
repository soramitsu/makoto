# The digest of generator inputs.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"

# package TEXT  A package p with more lines for its manifest.
generated() {
    rm -rf p
    mkdir -p p/src p/data/deep p/tools
    printf '[package]\nname = "p"\nversion = "0.1.0"\nedition = "2027"\n[toolchain]\nmakoto = "0.1.0"\n%s\n' "$1" > p/Kamotsu.toml
    printf 'fn main() {}\n' > p/src/main.mkt
    printf 'one\n' > p/data/one
    printf 'two\0\377' > p/data/deep/two
    : > p/data/empty
    printf x > p/tools/g.wasm
}
table() {
    printf '[generator]\ntool = "tools/g.wasm"\ntool_sha256 = "%s"\ninputs = %s\ninputs_sha256 = "%s"\noutputs = ["src/made.mkt"]\n' "$S" "$1" "$S"
}
pinned() { run --package p generate --inputs-digest; }

generated ''
pinned
run --package absent generate --inputs-digest
printf x > file
run --package file generate --inputs-digest
run generate --inputs-digest
run --package '' generate --inputs-digest
generated "$(table '[]')"
pinned
generated "$(table '["data/one"]')"
pinned
run --message-format json --package p generate --inputs-digest
run --package p/ generate --inputs-digest
cd p
run generate --inputs-digest
cd "$work"
cd p/src
run --package .. generate --inputs-digest
cd "$work"
ln -s p link
run --package link generate --inputs-digest
generated "$(table '["data/one", "data/empty", "data/deep/two"]')"
pinned
generated "$(table '["data/deep/two", "data/empty", "data/one"]')"
pinned
printf 'three' > p/data/one
pinned
rm p/tools/g.wasm p/src/main.mkt
pinned
rm p/data/empty
pinned
mkdir p/data/empty
pinned
rmdir p/data/empty
ln -s one p/data/empty
pinned
rm p/data/empty
mkfifo p/data/empty
pinned
rm p/data/empty
: > p/data/empty
chmod 000 p/data/empty
pinned
chmod 600 p/data/empty
mv p/data/deep p/data/moved
pinned
ln -s moved p/data/deep
pinned
rm p/data/deep
: > p/data/deep
pinned
# Sizes: a file above 32 MiB, and files that are too large together.
generated "$(table '["data/one"]')"
dd if=/dev/zero of=p/data/one bs=1048576 count=32 2> /dev/null
pinned
printf x >> p/data/one
pinned
generated "$(table '["data/empty", "data/one"]')"
dd if=/dev/zero of=p/data/one bs=1048576 count=32 2> /dev/null
pinned
printf x > p/data/empty
pinned
# Manifests.
for text in '[generator]' "$(table '["data/one", "data/one"]')" "$(table '["../one"]')" "$(table '["src/made.mkt"]')" \
    "$(table '["tools/g.wasm"]')" "$(table '[1]')" "$(table '"x"')"; do
    generated "$text"
    pinned
done
generated "$(table '["data/one"]')"
sed 's/makoto = "0.1.0"/makoto = "0.0.9"/' p/Kamotsu.toml > changed
cp changed p/Kamotsu.toml
pinned
printf '\377' >> p/Kamotsu.toml
pinned
printf 'a = ' > p/Kamotsu.toml
pinned
rm p/Kamotsu.toml
pinned
ln -s ../changed p/Kamotsu.toml
pinned

# A root of pinned packages. The object has the inputs.
library b two
library a one "$(table '["data/one"]' | sed 's|src/made.mkt|src/one.mkt|')
[dependencies]
b = { path = \"../b\" }
"
mkdir t/a/tools t/a/data
printf x > t/a/tools/g.wasm
printf 'one\n' > t/a/data/one
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run --package b generate --inputs-digest
run --message-format json --package b generate --inputs-digest
printf x > b/Kamotsu.toml
run --package b generate --inputs-digest
rm b/Kamotsu.toml
mkdir b/Kamotsu.lock
run --package b generate --inputs-digest
rmdir b/Kamotsu.lock
rm t/a/data/one
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run --package b generate --inputs-digest
library a one
pack '[edges.a]' '' a
run --package b generate --inputs-digest
rm b/objects/*/Kamotsu.toml
run --package b generate --inputs-digest
printf x > b/Kamotsu.sources.lock
run --package b generate --inputs-digest
