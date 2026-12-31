#!/bin/sh
# Test source locking only. This empty Wasm module has no generator entry
# point. Neither the recipe nor the package driver may execute it.
set -eu
pkg=${1:?supply the path to makoto-package}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-recipe.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
app="$tmp/app"
lib="$tmp/leaf"
mkdir -p "$app/src" "$lib/src" "$lib/tools"
printf '\000asm\001\000\000\000' > "$lib/tools/pinned.wasm"
echo 'pub fn value() -> u64 { return 42; }' > "$lib/src/base.mkt"
echo 'pub fn value() -> u64 ensures result == 42;' > "$lib/src/base.spec.mkt"
echo 'pub fn answer() -> u64 { return base::value(); }' > "$lib/src/calc.mkt"
echo 'pub fn answer() -> u64 ensures result == 42;' > "$lib/src/calc.spec.mkt"
echo 'fn main() { assert calc::answer() == 42; }' > "$app/src/main.mkt"
for name in app leaf; do
    cat > "$tmp/$name/Kamotsu.toml" <<TOML
[package]
name = "$name"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
TOML
done
cat >> "$app/Kamotsu.toml" <<'TOML'
[dependencies]
leaf = { path = "../leaf" }
TOML
# Independent SHA-256 of the two sources in byte order, framed with
# kamotsu.generator.inputs.v1 NUL then each path NUL and digest bytes.
cat >> "$lib/Kamotsu.toml" <<'TOML'
[library]
modules = ["calc", "base"]
[generator]
tool = "tools/pinned.wasm"
tool_sha256 = "93a44bbb96c751218e4c00d479e4c14358122a389acca16205b1e4d0dc5f9476"
inputs = ["src/base.mkt", "src/base.spec.mkt"]
inputs_sha256 = "3d32e068b345d77873aebc66d296e1118d18165a8d09294009fa0204a8bf35c7"
outputs = ["src/calc.mkt", "src/calc.spec.mkt"]
TOML
"$pkg" lock "$lib" > "$tmp/leaf.lock"
"$pkg" lock "$app" > "$tmp/app.lock"
"$pkg" source "$app" > "$tmp/original"
"$pkg" locked "$app" "$tmp/app.lock" | cmp - "$tmp/original"
"$pkg" build-locked "$app" "$tmp/app.lock" > "$tmp/app.c"
"${CC:-cc}" -std=c11 "$tmp/app.c" -o "$tmp/sample"
"$tmp/sample"

refuse() {
    status=0
    "$pkg" "$@" > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Unexpected acceptance or output for $label ($1)" >&2
        exit 1
    fi
}
invalid() {
    label=$1
    refuse lock "$lib"
    refuse source "$app"
    refuse locked "$app" "$tmp/app.lock"
}
edit() {
    cp "$2" "$tmp/original-file"
    sed "$3" "$tmp/original-file" > "$2"
    invalid "$1"
    mv "$tmp/original-file" "$2"
}
m="$lib/Kamotsu.toml"
for field in tool tool_sha256 inputs inputs_sha256 outputs; do
    edit "omitted $field" "$m" "/^$field =/d"
done
edit tool-pin "$m" 's/93a44/03a44/'
edit inputs-pin "$m" 's/3d32e/4d32e/'
edit uppercase "$m" 's/93a44/93A44/'
edit overlap "$m" 's|src/calc.mkt|src/base.mkt|'
edit output-alias "$m" 's|src/calc.mkt|src/Calc.mkt|'
edit input-alias "$m" 's|src/base.mkt|src/Base.mkt|'
edit duplicate "$m" 's|src/base.spec.mkt|src/base.mkt|'
edit reordered "$m" 's|"src/base.mkt", "src/base.spec.mkt"|"src/base.spec.mkt", "src/base.mkt"|'
edit empty "$m" 's/^outputs = .*/outputs = []/'
edit nonmodule "$m" 's|src/calc.mkt|src/ghost.mkt|'
edit missing-proof "$m" 's|src/calc.mkt|src/calc.proof.mkt|'
edit missing-companion "$m" 's|src/calc.spec.mkt|src/fake.spec.mkt|'
edit absolute "$m" 's|tools/pinned|/tools/pinned|'
edit parent "$m" 's|tools/pinned|../tools/pinned|'
edit hidden "$m" 's|tools/pinned|tools/.pinned|'
edit extra-level "$m" 's|tools/pinned|tools/data/pinned|'
edit traversal "$m" 's|src/calc.mkt|src/../calc.mkt|'
edit input "$lib/src/base.mkt" 's/42/41/'
edit input-spec "$lib/src/base.spec.mkt" 's/42/41/'
for path in tools/pinned.wasm src/calc.mkt src/calc.spec.mkt tools src; do
    mv "$lib/$path" "$tmp/saved"
    invalid "missing $path"
    ln -s "$tmp/saved" "$lib/$path"
    invalid "symlink $path"
    mv "$lib/$path" "$tmp/symlink"
    mv "$tmp/saved" "$lib/$path"
    unlink "$tmp/symlink"
done
cp "$lib/tools/pinned.wasm" "$tmp/tool"
printf '\000' >> "$lib/tools/pinned.wasm"
invalid changed-tool
mv "$tmp/tool" "$lib/tools/pinned.wasm"
for path in src/calc.mkt src/calc.spec.mkt Kamotsu.toml; do
    label="stale output or manifest $path"
    cp "$lib/$path" "$tmp/saved"
    case "$path" in
        Kamotsu.toml) echo '# same recipe, new bytes' >> "$lib/$path" ;;
        *) echo '// changed source' >> "$lib/$path" ;;
    esac
    "$pkg" lock "$app" > "$tmp/new"
    refuse locked "$app" "$tmp/app.lock"
    refuse build-locked "$app" "$tmp/app.lock"
    mv "$tmp/saved" "$lib/$path"
done
cp "$lib/src/calc.mkt" "$tmp/calc"
echo 'fn denied() uses io {}' >> "$lib/src/calc.mkt"
invalid denied-output-effect
mv "$tmp/calc" "$lib/src/calc.mkt"
echo '#[derive(Copy, Eq)] enum Flag { Only, }' >> "$lib/src/calc.spec.mkt"
"$pkg" source "$app" | grep -Fqx '#[derive(Copy, Eq)] enum Flag { Only, }'
edit bad-derive "$lib/src/calc.spec.mkt" 's/Copy, Eq/Copy, Fake/'
edit extra-derive "$lib/src/calc.spec.mkt" 's/Copy, Eq/Copy, Eq, io/'
edit wrong-target "$lib/src/calc.spec.mkt" 's/enum Flag/fn other()/'
edit fake-frame "$lib/src/calc.spec.mkt" 's/enum Flag/#file injected/'
edit missing-name "$lib/src/calc.spec.mkt" 's/enum Flag/enum/'
echo 'Generator recipe, locked sources, capability and enum attribute tests passed.'
