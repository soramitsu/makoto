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
# valid and resolvable on its own. Both local and directly declared
# suppliers remain in scope under strict mode.
sed 's/strict_dependencies = true/strict_dependencies = false/' "$tmp/base" > "$manifest"
cat "$tmp/deps" >> "$manifest"
"$driver" lock "$pkg" > "$tmp/ordinary"
cat "$tmp/base" "$tmp/deps" > "$manifest"
"$driver" lock "$pkg" > "$tmp/direct-local"
refuse locked "$pkg" "$tmp/ordinary"
build_both "$pkg" "$tmp/direct-local"
cp "$pkg/src/main.mkt" "$tmp/main-local"
sed 's/local::answer/supplier::value/;s/answer()/value()/' "$tmp/main-local" > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$tmp/direct-import"
build_both "$pkg" "$tmp/direct-import"
sed 's/local::answer/undeclared::value/;s/answer()/value()/' "$tmp/main-local" > "$pkg/src/main.mkt"
refuse lock "$pkg"
refuse source "$pkg"
cat "$tmp/deps" "$tmp/base" > "$manifest"
refuse lock "$pkg"
mv "$tmp/main-local" "$pkg/src/main.mkt"
sed '/strict_dependencies/d' "$tmp/base" > "$manifest"
cat "$tmp/deps" >> "$manifest"
sed '/^edition =/a\
strict_dependencies = true
' "$pkg/dep/Kamotsu.toml" > "$tmp/strict-lib"
cp "$tmp/strict-lib" "$pkg/dep/Kamotsu.toml"
"$driver" lock "$pkg" > "$tmp/leaf-pin"
"$driver" source "$pkg" > "$tmp/leaf-source"
"$driver" locked "$pkg" "$tmp/leaf-pin" | cmp - "$tmp/leaf-source"
refuse locked "$pkg" "$tmp/ordinary"
build_both "$pkg" "$tmp/leaf-pin"

# The consumer's local module is in the combined stream. It is outside
# the leaf's own scope in each of the three source roles.
body=$pkg/dep/src/supplier.mkt
spec=$pkg/dep/src/supplier.spec.mkt
proof=$pkg/dep/src/supplier.proof.mkt
cp "$body" "$tmp/leaf-body"
cp "$spec" "$tmp/leaf-spec"
reject_leaf() {
    refuse lock "$pkg"
    refuse source "$pkg"
    refuse locked "$pkg" "$tmp/leaf-pin"
    refuse build-locked "$pkg" "$tmp/leaf-pin"
    refuse build-checked-locked "$pkg" "$tmp/leaf-pin"
}
echo 'pub fn value() -> usize { local :: answer() }' > "$body"
reject_leaf
echo 'use local::answer;' > "$body"
echo 'pub fn value() -> usize { answer() }' >> "$body"
reject_leaf
cp "$tmp/leaf-body" "$body"
echo 'pub fn value() -> usize ensures result == local::answer();' > "$spec"
reject_leaf
cp "$tmp/leaf-spec" "$spec"
echo 'use local::claimed;' > "$proof"
reject_leaf
mv "$proof" "$tmp/disallowed-proof"

# Seq is a reserved type. In a scoped dependency only the intrinsic
# zero-argument constructor may use this spelling in a qualified path.
cat >> "$spec" <<'MKT'
spec fn ascending(n: int) -> Seq<int>
    requires n >= 0
    decreases n
{
    if n == 0 { Seq :: empty ( ) } else { ascending(n - 1).push(n) }
}
MKT
"$driver" lock "$pkg" > "$tmp/seq-pin"
"$driver" locked "$pkg" "$tmp/seq-pin" > "$tmp/seq-source"
grep -q 'Seq :: empty ( )' "$tmp/seq-source"
refuse locked "$pkg" "$tmp/leaf-pin"
build_both "$pkg" "$tmp/seq-pin"
cp "$spec" "$tmp/seq-spec"
for spelling in 'Seq::empty' 'Seq::empty(1)' 'Seq::empty_extra()' \
    'Seq::other()' 'Seq::empty()::answer' 'supplier::Seq::empty()' \
    'seq::empty()' 'Seq::empty() + local::answer()'; do
    sed "s/Seq :: empty ( )/$spelling/" "$tmp/seq-spec" > "$spec"
    reject_leaf
    refuse locked "$pkg" "$tmp/seq-pin"
done
cp "$tmp/seq-spec" "$spec"
echo 'use Seq::empty;' > "$body"
cat "$tmp/leaf-body" >> "$body"
reject_leaf
cp "$tmp/leaf-body" "$body"
sed 's/\["supplier"\]/["Seq","supplier"]/' "$tmp/strict-lib" > "$pkg/dep/Kamotsu.toml"
echo 'pub fn empty() -> usize { 0 }' > "$pkg/dep/src/Seq.mkt"
echo 'pub fn empty() -> usize ensures result == 0;' > "$pkg/dep/src/Seq.spec.mkt"
reject_leaf
cp "$tmp/strict-lib" "$pkg/dep/Kamotsu.toml"
"$driver" lock "$pkg" | cmp - "$tmp/seq-pin"
cp "$tmp/leaf-spec" "$spec"
"$driver" lock "$pkg" | cmp - "$tmp/leaf-pin"

# A second module of the same library is available through an import.
sed 's/\["supplier"\]/["helpers","supplier"]/' "$tmp/strict-lib" > "$pkg/dep/Kamotsu.toml"
echo 'pub fn answer() -> usize { 42 }' > "$pkg/dep/src/helpers.mkt"
echo 'pub fn answer() -> usize ensures result == 42;' > "$pkg/dep/src/helpers.spec.mkt"
echo '// local::answer is a comment' > "$body"
echo 'use helpers::answer;' >> "$body"
echo 'pub fn value() -> usize { answer() }' >> "$body"
"$driver" lock "$pkg" > "$tmp/two-modules"
refuse locked "$pkg" "$tmp/leaf-pin"
build_both "$pkg" "$tmp/two-modules"
cp "$tmp/leaf-body" "$body"
cp "$tmp/strict-lib" "$pkg/dep/Kamotsu.toml"
"$driver" lock "$pkg" | cmp - "$tmp/leaf-pin"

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
sed 's/^fn private_value/mod local; fn private_value/' "$tmp/private" > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$tmp/private-modular"
refuse locked "$pkg" "$tmp/private-pin"
build_both "$pkg" "$tmp/private-modular"
for edit in 's/^fn private_value/pub fn private_value/' 's/^fn main/mod local; fn main/' 's/^fn main/impl T {} fn main/'; do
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
echo "pub spec fn expected() -> usize { 41 }" >> "$pkg/other/src/extra.spec.mkt"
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

# A strict dependency with an explicitly public child is isolated from
# the consumer, even when the consumer links the same child directly.
cp "$manifest" "$tmp/diamond"
cp "$pkg/dep/Kamotsu.toml" "$tmp/ordinary-edge"
cp "$tmp/strict-lib" "$pkg/dep/Kamotsu.toml"
printf '[dependencies]\nother = { path = "../other", visibility = "public" }\n' >> "$pkg/dep/Kamotsu.toml"
cp "$pkg/dep/Kamotsu.toml" "$tmp/public-edge"
cp "$pkg/other/Kamotsu.toml" "$tmp/other-base"
echo 'pub fn value() -> usize { extra::missing() + 1 }' > "$body"
echo 'pub fn value() -> usize ensures result == extra::expected() + 1;' > "$spec"
"$driver" lock "$pkg" > "$tmp/joint"
"$driver" source "$pkg" > "$tmp/joint-source"
"$driver" locked "$pkg" "$tmp/joint" | cmp - "$tmp/joint-source"
refuse locked "$pkg" "$tmp/transitive-pin"
build_both "$pkg" "$tmp/joint"
reject_joint() {
    refuse lock "$pkg"
    refuse source "$pkg"
    refuse locked "$pkg" "$tmp/joint"
    refuse build-locked "$pkg" "$tmp/joint"
    refuse build-checked-locked "$pkg" "$tmp/joint"
}
sed 's/, visibility = "public"//' "$tmp/public-edge" > "$pkg/dep/Kamotsu.toml"
reject_joint
cp "$tmp/public-edge" "$pkg/dep/Kamotsu.toml"
cp "$pkg/other/src/extra.mkt" "$tmp/simple-extra"
echo 'pub fn missing() -> usize { supplier::value() }' > "$pkg/other/src/extra.mkt"
reject_joint
sed '/^dep =/d' "$tmp/diamond" > "$manifest"
echo 'dep = { path = "dep" }' >> "$manifest"
reject_joint
cp "$tmp/simple-extra" "$pkg/other/src/extra.mkt"
"$driver" lock "$pkg" > "$tmp/reverse"
refuse locked "$pkg" "$tmp/joint"
build_both "$pkg" "$tmp/reverse"

# Only the strict supplier names extra. Its consumer can call the
# supplier but cannot name extra in a path, import or contract.
cp "$manifest" "$tmp/reverse-edges"
cp "$pkg/src/main.mkt" "$tmp/direct-main"
cat "$tmp/base" "$tmp/deps" > "$manifest"
cp "$tmp/private" "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$tmp/indirect"
"$driver" source "$pkg" > "$tmp/indirect-source"
"$driver" locked "$pkg" "$tmp/indirect" | cmp - "$tmp/indirect-source"
grep -q '^#file extra$' "$tmp/indirect-source"
build_both "$pkg" "$tmp/indirect"
reject_indirect() {
    refuse lock "$pkg"
    refuse source "$pkg"
    refuse locked "$pkg" "$1"
    refuse build-locked "$pkg" "$1"
    refuse build-checked-locked "$pkg" "$1"
}
for edit in 's/supplier::value()/extra :: missing() + 1/' \
    's/^fn private_value/use extra::missing; fn private_value/' \
    's/result == 42/result == extra::expected() + 1/' \
    's/^fn private_value/pub fn private_value/'; do
    sed "$edit" "$tmp/private" > "$pkg/src/main.mkt"
    reject_indirect "$tmp/indirect"
done
cp "$tmp/private" "$pkg/src/main.mkt"
cp "$tmp/ordinary-edge" "$pkg/dep/Kamotsu.toml"
reject_indirect "$tmp/indirect"
cp "$tmp/public-edge" "$pkg/dep/Kamotsu.toml"

# The same graph as a library checks all three consumer source roles.
mv "$pkg/src/main.mkt" "$tmp/indirect-main"
sed 's/ }$/, visibility = "public" }/' "$manifest" > "$tmp/library"
cp "$tmp/library" "$manifest"
printf '\n[library]\nmodules = ["api"]\n' >> "$manifest"
echo 'pub fn answer() -> usize { supplier::value() }' > "$pkg/src/api.mkt"
echo 'pub fn answer() -> usize ensures result == 42;' > "$pkg/src/api.spec.mkt"
"$driver" lock "$pkg" > "$tmp/indirect-library"
build_both "$pkg" "$tmp/indirect-library"
for file in api.mkt api.spec.mkt; do
    cp "$pkg/src/$file" "$tmp/good"
    echo 'use extra::missing;' >> "$pkg/src/$file"
    reject_indirect "$tmp/indirect-library"
    mv "$tmp/good" "$pkg/src/$file"
done
echo 'use extra::expected;' > "$pkg/src/api.proof.mkt"
reject_indirect "$tmp/indirect-library"
mv "$pkg/src/api.proof.mkt" "$tmp/hidden"
for file in "$body" "$spec"; do
    cp "$file" "$tmp/good"
    echo 'pub type Leak = extra::Token;' >> "$file"
    reject_indirect "$tmp/indirect-library"
    mv "$tmp/good" "$file"
done
"$driver" lock "$pkg" | cmp - "$tmp/indirect-library"
cp "$tmp/reverse-edges" "$manifest"
mv "$tmp/direct-main" "$pkg/src/main.mkt"

# The consumer declares the extra library. A strict intermediate
# package that lacks this edge must not inherit access via its child.
mkdir -p "$pkg/base/src"
sed 's/name = "other"/name = "base"/; s/\["extra"\]/["units"]/' "$tmp/other-base" > "$pkg/base/Kamotsu.toml"
echo 'pub fn one() -> usize { 1 }' > "$pkg/base/src/units.mkt"
echo 'pub fn one() -> usize ensures result == 1;' > "$pkg/base/src/units.spec.mkt"
printf '[dependencies]\nbase = { path = "../base" }\n' >> "$pkg/other/Kamotsu.toml"
echo 'base = { path = "base" }' >> "$manifest"
reject_joint
# A strict extra may depend on base, which the supplier cannot
# name. The direct path to extra must never erase the restriction
# inherited from the supplier, regardless of dependency order.
cp "$manifest" "$tmp/three"
cp "$pkg/other/Kamotsu.toml" "$tmp/ordinary-extra"
sed 's/name = "dep"/name = "other"/; s/\["supplier"\]/["extra"]/' \
    "$tmp/strict-lib" > "$pkg/other/Kamotsu.toml"
printf '[dependencies]\nbase = { path = "../base", visibility = "public" }\n' >> "$pkg/other/Kamotsu.toml"
cp "$body" "$tmp/good-supplier"
for order in "$tmp/diamond" "$tmp/reverse-edges"; do
    cp "$order" "$manifest"
    echo 'base = { path = "base" }' >> "$manifest"
    "$driver" lock "$pkg" > "$tmp/isolated"
    echo 'pub fn value() -> usize { units::one() + 41 }' > "$body"
    reject_indirect "$tmp/isolated"
    cp "$tmp/good-supplier" "$body"
    echo 'pub type Hidden = usize;' >> "$pkg/other/src/extra.mkt"
    reject_indirect "$tmp/isolated"
    cp "$tmp/simple-extra" "$pkg/other/src/extra.mkt"
    "$driver" lock "$pkg" | cmp - "$tmp/isolated"
done
cp "$tmp/ordinary-extra" "$pkg/other/Kamotsu.toml"
cp "$tmp/three" "$manifest"
echo 'base = { path = "../base", visibility = "public" }' >> "$pkg/dep/Kamotsu.toml"
"$driver" lock "$pkg" > "$tmp/closure"
"$driver" source "$pkg" > "$tmp/closure-source"
"$driver" locked "$pkg" "$tmp/closure" | cmp - "$tmp/closure-source"
build_both "$pkg" "$tmp/closure"
cp "$tmp/other-base" "$pkg/other/Kamotsu.toml"
cp "$tmp/ordinary-edge" "$pkg/dep/Kamotsu.toml"
cp "$tmp/leaf-body" "$body"
cp "$tmp/leaf-spec" "$spec"
cp "$tmp/diamond" "$manifest"
"$driver" lock "$pkg" | cmp - "$tmp/transitive-pin"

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

