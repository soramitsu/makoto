#!/bin/sh
# A nested conformance package can import its library via ../.. without
# granting embedded traversal, absolute paths, or additional capabilities.
set -eu
package=${1:?supply makoto-package}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-parent.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
lib=$tmp/original
probe=$lib/conformance/lengths
mkdir -p "$lib/src" "$probe/src"
cat > "$lib/Kamotsu.toml" <<'TOML'
[package]
name = "payload"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[library]
modules = ["payload"]
[capabilities]
alloc = true
TOML
echo 'pub fn answer() -> u8 { 42 } pub fn extra() uses alloc {}' > "$lib/src/payload.mkt"
cat > "$tmp/manifest" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
[dependencies]
TOML
echo 'fn main() { assert payload::answer() == 42; }' > "$probe/src/main.mkt"
route() {
    cp "$tmp/manifest" "$probe/Kamotsu.toml"
    printf 'payload = { path = "%s" }\n' "$1" >> "$probe/Kamotsu.toml"
}
refuse() {
    code=0
    "$package" "$@" > "$tmp/output" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/output" ]; then
        echo "Expected resolver refusal for $*" >&2
        exit 1
    fi
}

route '../..'
"$package" freeze "$probe" "$tmp/lock"
"$package" locked "$probe" "$tmp/lock" > "$tmp/original-stream"
grep -q '^#file payload' "$tmp/original-stream"
cp -R "$lib" "$tmp/moved"
"$package" locked "$tmp/moved/conformance/lengths" "$tmp/lock" > "$tmp/moved-stream"
cmp "$tmp/original-stream" "$tmp/moved-stream"
mkdir "$probe/deeper"
cp -R "$probe/src" "$probe/deeper/"
sed 's|"../.."|"../../.."|' "$probe/Kamotsu.toml" > "$probe/deeper/Kamotsu.toml"
"$package" source "$probe/deeper" > "$tmp/deeper-stream"
cmp "$tmp/original-stream" "$tmp/deeper-stream"
# Every route below is either malformed or reaches the same physical
# directory with a spelling disallowed by the manifest.
for path in '..//..' '../../' '.././..' './../..' '../../src/..' '..\..' "$lib" '.' '...' '/..'; do
    route "$path"
    refuse lock "$probe"
    refuse source "$probe"
done
route '../..'
sed 's/alloc = true/alloc = false/' "$probe/Kamotsu.toml" > "$tmp/denied"
cp "$tmp/denied" "$probe/Kamotsu.toml"
refuse lock "$probe"
route '../..'
printf '\n' >> "$lib/src/payload.mkt"
refuse locked "$probe" "$tmp/lock"
printf '[dependencies]\nprobe = { path = "conformance/lengths" }\n' >> "$lib/Kamotsu.toml"
refuse source "$probe"
echo 'Parent-only dependency routes, relocation, pinning and refusal cases passed.'
