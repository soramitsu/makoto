#!/bin/sh
# Explicit direct dependency declarations preserve the original root, including
# comments and declaration order. The branch through mid must constrain leaf,
# even though the root requests leaf before mid.
set -eu
compiler=${1:?supply seed compiler}
package=${2:?supply package manager}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-explicit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
app=$tmp/app
mid=$tmp/mid
leaf=$tmp/leaf
tail=$tmp/tail
for name in app mid leaf tail; do
    mkdir -p "$tmp/$name/src"
    cat > "$tmp/$name/Kamotsu.toml" <<MKT
[package]
name = "$name"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
MKT
    if [ "$name" != app ]; then
        printf '[library]\nmodules = ["%s"]\n' "$name" >> "$tmp/$name/Kamotsu.toml"
    fi
done
cat >> "$app/Kamotsu.toml" <<'MKT'
[dependencies]
mid = { path = "../mid" }
leaf = { path = "../leaf" }
MKT
cat >> "$mid/Kamotsu.toml" <<'MKT'
[dependencies]
leaf = { path = "../leaf" }
MKT
cat >> "$leaf/Kamotsu.toml" <<'MKT'
[dependencies]
tail = { path = "../tail" }
MKT
cat > "$app/src/main.mkt" <<'MKT'
// A declared dependency can precede a local module.
mod leaf;
mod local;
mod mid;
// The undeclared transitive module follows these imports.
fn main() uses io {
    print_uint(leaf::value() + local::one() + mid::value());
}
MKT
echo 'pub fn one() -> u64 { return 1; }' > "$app/src/local.mkt"
echo 'pub fn value() -> u64 { return leaf::value() + 1; }' > "$mid/src/mid.mkt"
echo 'pub fn value() -> u64 { return 20; }' > "$tail/src/tail.mkt"
cat > "$leaf/src/leaf.mkt" <<'MKT'
pub fn value() -> u64 { return tail::value(); }
fn scratch() uses alloc { let data: Vec<u8> = vec_new(); }
MKT
cat > "$leaf/src/leaf.spec.mkt" <<'MKT'
pub fn value() -> u64
    ensures result == 20;
example value() admits 20;
example value() forbids 0;
MKT

"$package" freeze "$app" "$tmp/pin"
"$package" locked "$app" "$tmp/pin" > "$tmp/input"
sed -n 's/^#file //p' "$tmp/input" > "$tmp/order"
printf '%s\n' leaf local mid tail | cmp - "$tmp/order"
[ "$(grep -c '^#spec leaf$' "$tmp/input")" -eq 1 ]
sed '/^mod tail;$/d; /^#file /,$d' "$tmp/input" > "$tmp/root"
{ cat "$app/src/main.mkt"; printf '\n'; } | cmp - "$tmp/root"
"$compiler" < "$tmp/input" > "$tmp/by-stream.c"
"$package" build-locked "$app" "$tmp/pin" > "$tmp/by-package.c"
cmp "$tmp/by-stream.c" "$tmp/by-package.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/by-stream.c" -o "$tmp/run"
[ "$("$tmp/run")" = 42 ]

# Compute the lock independently, including the explicit manifest and
# spec once each and all automatically inherited dependencies.
record() {
    cat "$1"
    printf '\000'
}
module() {
    printf '%s\000' "$2"
    record "$1/src/$2.mkt"
    if [ -f "$1/src/$2.spec.mkt" ]; then record "$1/src/$2.spec.mkt"; else printf '\000'; fi
}
{
    printf 'makoto.seed.sources.v1\000'
    record "$app/Kamotsu.toml"
    record "$app/src/main.mkt"
    record "$leaf/Kamotsu.toml"
    module "$leaf" leaf
    module "$app" local
    record "$mid/Kamotsu.toml"
    module "$mid" mid
    record "$tail/Kamotsu.toml"
    module "$tail" tail
} > "$tmp/log"
if command -v sha256sum >/dev/null 2>&1; then
    answer=$(sha256sum < "$tmp/log")
else
    answer=$(shasum -a 256 < "$tmp/log")
fi
printf 'makoto-seed/1 sha256:%s\n' "${answer%% *}" | cmp - "$tmp/pin"

reject() {
    code=0
    "$package" "$@" > "$tmp/out" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected failure without output for $1" >&2
        exit 1
    fi
}
refuse() {
    reject lock "$app"
    reject source "$app"
    reject locked "$app" "$tmp/pin"
}
cp "$app/src/main.mkt" "$tmp/main"
for extra in 'mod leaf;' 'mod Leaf;' 'mod tail;' 'mod missing;'; do
    { echo "$extra"; cat "$tmp/main"; } > "$app/src/main.mkt"
    refuse
done
cp "$tmp/main" "$app/src/main.mkt"
cp "$app/Kamotsu.toml" "$tmp/app.toml"
sed '/^leaf = /d' "$tmp/app.toml" > "$app/Kamotsu.toml"
refuse
cp "$tmp/app.toml" "$app/Kamotsu.toml"
for suffix in mkt spec.mkt proof.mkt; do
    : > "$app/src/leaf.$suffix"
    refuse
    rm "$app/src/leaf.$suffix"
    ln -s "$tmp/missing" "$app/src/leaf.$suffix"
    refuse
    rm "$app/src/leaf.$suffix"
done
for package_dir in "$mid" "$leaf" "$app"; do
    cp "$package_dir/Kamotsu.toml" "$tmp/orig"
    sed 's/alloc = true/alloc = false/' "$tmp/orig" > "$package_dir/Kamotsu.toml"
    refuse
    cp "$tmp/orig" "$package_dir/Kamotsu.toml"
done
cp "$leaf/Kamotsu.toml" "$tmp/leaf.toml"
sed 's/"leaf"\]/"leaf", "other"]/' "$tmp/leaf.toml" > "$leaf/Kamotsu.toml"
echo 'pub fn other() -> bool { true }' > "$leaf/src/other.mkt"
refuse
cp "$tmp/leaf.toml" "$leaf/Kamotsu.toml"
for file in "$leaf/Kamotsu.toml" "$leaf/src/leaf.mkt" "$leaf/src/leaf.spec.mkt" "$tail/src/tail.mkt"; do
    cp "$file" "$tmp/orig"
    printf '\n' >> "$file"
    "$package" source "$app" > "$tmp/changed"
    reject locked "$app" "$tmp/pin"
    reject build-locked "$app" "$tmp/pin"
    cp "$tmp/orig" "$file"
done
"$package" locked "$app" "$tmp/pin" | cmp - "$tmp/input"
echo 'Explicit direct modules, shared grants, exact source lock and refusal controls passed.'
