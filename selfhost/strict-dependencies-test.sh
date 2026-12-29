#!/bin/sh
# Strict roots may expose packages when every package in the graph
# has an explicit public edge. Also test the private binary subset.
# Unsupported strict cases must fail before any source or lock is emitted.
set -eu
driver=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-strict.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Strict package check failed (%s)\n' "$1" >&2; exit 1; }
pkg=$tmp/pkg
mkdir -p "$pkg/src" "$pkg/dep/src"
manifest=$pkg/Kamotsu.toml
cat > "$tmp/base" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
alloc = true
TOML
cat > "$pkg/src/main.mkt" <<'MKT'
mod local;
use std::bytes::equal;
use local::answer;
fn main() {
    assert equal(b"a",b"a") && answer() == 42;
}
MKT
echo 'pub fn answer() -> usize { 42 }' > "$pkg/src/local.mkt"
echo 'pub fn answer() -> usize ensures result == 42;' > "$pkg/src/local.spec.mkt"
cat > "$pkg/dep/Kamotsu.toml" <<'TOML'
[package]
name = "dep"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[library]
modules = ["supplier"]
TOML
echo 'pub fn value() -> usize { 42 }' > "$pkg/dep/src/supplier.mkt"
echo 'pub fn value() -> usize ensures result == 42;' > "$pkg/dep/src/supplier.spec.mkt"
cat > "$tmp/deps" <<'TOML'
[dependencies]
dep = { path = "dep" }
TOML
refuse() {
    rc=0
    "$driver" "$@" > "$tmp/bad" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$tmp/bad" ] || fail "$1 refusal"
    grep -q 'makoto-package:' "$tmp/error" || fail "$1 diagnostic"
}
reject() {
    sed "$1" "$tmp/base" > "$manifest"
    if cmp -s "$tmp/base" "$manifest"; then fail "missing mutation $1"; fi
    refuse lock "$pkg"
    refuse source "$pkg"
}
build_both() {
    for mode in build build-checked; do
        "$driver" "$mode" "$1" > "$tmp/app.c"
        "$driver" "$mode-locked" "$1" "$2" > "$tmp/locked.c"
        cmp "$tmp/app.c" "$tmp/locked.c"
        "${CC:-cc}" -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/app.c" -o "$tmp/app"
        "$tmp/app"
    done
}
cp "$tmp/base" "$manifest"
"$driver" lock "$pkg" > "$tmp/pin"
"$driver" source "$pkg" > "$tmp/input"
"$driver" locked "$pkg" "$tmp/pin" > "$tmp/locked"
cmp "$tmp/input" "$tmp/locked"
build_both "$pkg" "$tmp/pin"
# An explicit, empty dependency table is also edge-free.
cat "$tmp/base" > "$manifest"
echo '[dependencies]' >> "$manifest"
"$driver" lock "$pkg" > "$tmp/empty"
sed 's/strict_dependencies = true/strict_dependencies = false/' "$tmp/base" > "$manifest"
"$driver" source "$pkg" > "$tmp/disabled"
cmp "$tmp/input" "$tmp/disabled"
refuse locked "$pkg" "$tmp/pin"
refuse build-locked "$pkg" "$tmp/pin"
refuse build-checked-locked "$pkg" "$tmp/pin"
reject '/strict_dependencies/p'
reject 's/strict_dependencies = true/strict_dependencies = "true"/'
reject 's/strict_dependencies = true/strict_dependencies = TRUE/'
reject 's/strict_dependencies = true/strict_dependencies = 1/'
reject 's/strict_dependencies = true/strict_dependencies = true false/'
reject 's/strict_dependencies = true/strict_dependencies = truex/'
reject 's/strict_dependencies = true/strict_dependency = true/'
sed '/strict_dependencies/d' "$tmp/base" > "$manifest"
echo 'strict_dependencies = true' >> "$manifest"
refuse lock "$pkg"
# Explicit false has the prior non-strict behavior. The dependency is
# valid and resolvable on its own, so failures below test strict mode.
sed 's/strict_dependencies = true/strict_dependencies = false/' "$tmp/base" > "$manifest"
cat "$tmp/deps" >> "$manifest"
"$driver" lock "$pkg" > "$tmp/ordinary"
cat "$tmp/base" "$tmp/deps" > "$manifest"
refuse lock "$pkg"
refuse source "$pkg"
cat "$tmp/deps" "$tmp/base" > "$manifest"
refuse lock "$pkg"
sed '/strict_dependencies/d' "$tmp/base" > "$manifest"
cat "$tmp/deps" >> "$manifest"
sed '/^edition =/a\
strict_dependencies = true
' "$pkg/dep/Kamotsu.toml" > "$tmp/strict-lib"
cp "$tmp/strict-lib" "$pkg/dep/Kamotsu.toml"
refuse lock "$pkg"
refuse source "$pkg"
refuse locked "$pkg" "$tmp/ordinary"

# The same strict library has no foreign package to expose as a
# standalone root. No synthetic entry may be supplied by the caller.
"$driver" lock "$pkg/dep" > "$tmp/standalone-pin"
"$driver" source "$pkg/dep" > "$tmp/standalone-source"
"$driver" locked "$pkg/dep" "$tmp/standalone-pin" > "$tmp/standalone-locked"
cmp "$tmp/standalone-source" "$tmp/standalone-locked"
grep -q '^#file supplier$' "$tmp/standalone-locked"
build_both "$pkg/dep" "$tmp/standalone-pin"
echo 'fn main() {}' > "$pkg/dep/src/main.mkt"
refuse lock "$pkg/dep"
mv "$pkg/dep/src/main.mkt" "$tmp/unused-main"
echo '[dependencies]' >> "$pkg/dep/Kamotsu.toml"
"$driver" lock "$pkg/dep" > "$tmp/strict-empty-library"
refuse locked "$pkg/dep" "$tmp/standalone-pin"

# The root uses only private code, with a direct edge to every package.
sed '/strict_dependencies/d' "$tmp/strict-lib" > "$pkg/dep/Kamotsu.toml"
cat "$tmp/base" "$tmp/deps" > "$manifest"
cat > "$tmp/private" <<'MKT'
// pub mod impl
fn private_value() -> usize ensures result == 42 { supplier::value() }
fn main() { let got = private_value(); assert got == 42; }
MKT
cp "$tmp/private" "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$tmp/private-pin"
"$driver" source "$pkg" > "$tmp/direct"
"$driver" locked "$pkg" "$tmp/private-pin" > "$tmp/locked"
cmp "$tmp/direct" "$tmp/locked"
grep -q '^#file supplier$' "$tmp/locked"
build_both "$pkg" "$tmp/private-pin"
for edit in 's/^fn private_value/pub fn private_value/' 's/^fn private_value/mod local; fn private_value/' 's/^fn main/impl T {} fn main/'; do
    sed "$edit" "$tmp/private" > "$pkg/src/main.mkt"
    if cmp -s "$tmp/private" "$pkg/src/main.mkt"; then fail "missing mutation $edit"; fi
    refuse lock "$pkg"
    refuse source "$pkg"
    refuse locked "$pkg" "$tmp/private-pin"
done
cp "$tmp/private" "$pkg/src/main.mkt"
echo 'use supplier::value;' > "$pkg/src/main.spec.mkt"
refuse lock "$pkg"
mv "$pkg/src/main.spec.mkt" "$pkg/src/main.proof.mkt"
refuse lock "$pkg"
mv "$pkg/src/main.proof.mkt" "$tmp/unused"

# An indirect edge introduces an undeclared package in the closure.
mkdir -p "$pkg/other/src"
sed 's/name = "dep"/name = "other"/; s/\["supplier"\]/["extra"]/' "$pkg/dep/Kamotsu.toml" > "$pkg/other/Kamotsu.toml"
echo 'pub fn missing() -> usize { 41 }' > "$pkg/other/src/extra.mkt"
echo 'pub fn missing() -> usize ensures result == 41;' > "$pkg/other/src/extra.spec.mkt"
printf '[dependencies]\nother = { path = "../other" }\n' >> "$pkg/dep/Kamotsu.toml"
sed 's/supplier::value()/extra::missing() + 1/' "$tmp/private" > "$pkg/src/main.mkt"
refuse lock "$pkg"
refuse source "$pkg"
refuse build-checked-locked "$pkg" "$tmp/private-pin"
sed 's/strict_dependencies = true/strict_dependencies = false/' "$tmp/base" > "$manifest"
cat "$tmp/deps" >> "$manifest"
"$driver" lock "$pkg" > "$tmp/transitive-ordinary"
cat "$tmp/base" "$tmp/deps" > "$manifest"
echo 'other = { path = "other" }' >> "$manifest"
"$driver" lock "$pkg" > "$tmp/transitive-pin"
"$driver" locked "$pkg" "$tmp/transitive-pin" > "$tmp/locked"
grep -q '^#file extra$' "$tmp/locked"
refuse locked "$pkg" "$tmp/transitive-ordinary"

# Exposing the dependency's type in a public signature is an R14
# violation. Its private counterpart is permitted with both direct edges.
echo 'pub struct Token { pub v: usize }' >> "$pkg/other/src/extra.spec.mkt"
cat > "$pkg/src/main.mkt" <<'MKT'
fn value(item: extra::Token) -> usize ensures result == item.v { item.v }
fn main() { let got = value(extra::Token { v: 42 }); assert got == 42; }
MKT
"$driver" lock "$pkg" > "$tmp/typed-pin"
"$driver" locked "$pkg" "$tmp/typed-pin" > "$tmp/typed"
grep -q '^#file extra$' "$tmp/typed"
sed 's/^fn value/pub fn value/' "$pkg/src/main.mkt" > "$tmp/exposed"
cp "$tmp/exposed" "$pkg/src/main.mkt"
refuse lock "$pkg"
refuse source "$pkg"
refuse build-locked "$pkg" "$tmp/typed-pin"
refuse build-checked-locked "$pkg" "$tmp/typed-pin"
# A public declaration can expose Token only with a public edge to
# its owner. An edge to dep alone leaves the other package indirect.
sed 's/ }$/, visibility = "public" }/' "$manifest" > "$tmp/public"
cp "$tmp/public" "$manifest"
"$driver" lock "$pkg" > "$tmp/public-pin"
refuse locked "$pkg" "$tmp/typed-pin"
"$driver" source "$pkg" > "$tmp/public-source"
"$driver" locked "$pkg" "$tmp/public-pin" | cmp - "$tmp/public-source"
build_both "$pkg" "$tmp/public-pin"
for edit in '/^other =/d' '/^other =/s/, visibility = "public"//' '/^dep =/s/public/publicx/'; do
    sed "$edit" "$tmp/public" > "$manifest"
    if cmp -s "$manifest" "$tmp/public"; then fail "missing visibility edit"; fi
    refuse lock "$pkg"
    refuse source "$pkg"
    refuse locked "$pkg" "$tmp/public-pin"
done

# Check the same graph as a library, including its public companion.
mv "$pkg/src/main.mkt" "$tmp/exposed-main"
echo 'pub fn value(item: extra::Token) -> usize { item.v }' > "$pkg/src/client_api.mkt"
echo 'pub fn value(item: extra::Token) -> usize ensures result == item.v;' > "$pkg/src/client_api.spec.mkt"
cat "$tmp/public" > "$manifest"
printf '\n[library]\nmodules = ["client_api"]\n' >> "$manifest"
"$driver" lock "$pkg" > "$tmp/api-pin"
refuse locked "$pkg" "$tmp/public-pin"
"$driver" source "$pkg" > "$tmp/api-source"
"$driver" locked "$pkg" "$tmp/api-pin" | cmp - "$tmp/api-source"
grep -q '^#spec client_api$' "$tmp/api-source"
build_both "$pkg" "$tmp/api-pin"
cp "$manifest" "$tmp/api"
for edit in '/^other =/d' '/^other =/s/, visibility = "public"//' '/^dep =/s/, visibility = "public"//'; do
    sed "$edit" "$tmp/api" > "$manifest"
    if cmp -s "$manifest" "$tmp/api"; then fail "missing library edge edit"; fi
    refuse lock "$pkg"
    refuse source "$pkg"
    refuse locked "$pkg" "$tmp/api-pin"
    refuse build-locked "$pkg" "$tmp/api-pin"
    refuse build-checked-locked "$pkg" "$tmp/api-pin"
done
echo 'Strict packages passed locked builds, malformed manifests, changed pins and graph refusals.'

