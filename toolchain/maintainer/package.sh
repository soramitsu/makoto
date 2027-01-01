#!/bin/sh
# Qualify the Makoto package driver with an installed production compiler.
# Run from a frozen source checkout with an unused output directory.
#   sh toolchain/maintainer/package.sh toolchain target/toolchain/package-check
# The resulting local, unreviewed release is separate from the bootstrap.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 FROZEN_COMPILER_PACKAGE NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
seed=$1
out=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
installed=$(command -v "${KAMOTSU:-kamotsu}")
pkg=$out/package
mkdir -p "$(dirname "$out")"
mkdir "$out"
mkdir "$pkg" "$pkg/src"

# Freeze the same inputs as tools.sh, plus a policy that rules out partial
# functions. Neither the seed lock nor the installed package is modified.
cp "$here/tools/package.mkt" "$pkg/src/main.mkt"
for module in catalog tree resolver standard manifest digest files; do
    cp "$here/tools/$module.mkt" "$here/tools/$module.spec.mkt" "$pkg/src/"
done
set -- compiler statements expr storage scan modules symbols tokens number emit lex
for module do
    cp "$seed/src/$module.mkt" "$seed/src/$module.spec.mkt" "$pkg/src/"
done
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "seed_package"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
env = true
fs = true
MANIFEST
cat > "$pkg/Kotowari.toml" <<'POLICY'
[capabilities]
allow = ["io", "alloc", "env", "fs"]

[policy]
allow_partial = false
POLICY

# Use one immutable executable for all stages, even in a shared checkout.
tool=$out/compiler/bin/kamotsu
trap 'rm -rf "$out/compiler"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/maintainer/compiler.sh" "$installed" "$out/compiler"
"$tool" --package "$pkg" proof-coverage --report "$out/coverage.json"
"$tool" --package "$pkg" test --native
"$tool" --package "$pkg" build --release --native-proofs --unreviewed
release=$pkg/target/release/seed_package
"$tool" --package "$pkg" verify --unreviewed "$release.ofuda" "$release" --policy "$pkg/Kotowari.toml"
cp "$release" "$release.ofuda" "$pkg/Kamotsu.lock" "$out/"
cp -R "$release.evidence" "$out/"
"$tool" --package "$pkg" build --release --locked --unreviewed
cmp "$out/Kamotsu.lock" "$pkg/Kamotsu.lock"
cmp "$out/seed_package" "$release"
cmp "$out/seed_package.ofuda" "$release.ofuda"
diff -r "$out/seed_package.evidence" "$release.evidence"
echo 'Package driver independently verified and reproduced, including lock, Ofuda and native evidence.'

# Run only the freshly built executable from this checkout. Resolve the
# frozen package through the driver and compare with independent framing.
sh "$here/input.sh" "$pkg/src" catalog tree resolver standard manifest digest files "$@" > "$out/initial.mkt"
"$release" lock "$pkg" > "$out/package.seed.lock"
"$release" locked "$pkg" "$out/package.seed.lock" > "$out/snapshot.mkt"
cmp "$out/initial.mkt" "$out/snapshot.mkt"

# Check self-reproduction of the experimental C output separately. The S0
# verification above covers the native artifact and its stated contracts.
"$release" build-locked "$pkg" "$out/package.seed.lock" > "$out/driver.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$out/driver.c" -o "$out/package-c"
"$out/package-c" lock "$pkg" > "$out/self.seed.lock"
cmp "$out/package.seed.lock" "$out/self.seed.lock"
"$out/package-c" build-locked "$pkg" "$out/self.seed.lock" > "$out/self.c"
cmp "$out/driver.c" "$out/self.c"
echo 'Rebuilt package driver produced identical source lock and C bytes.'

# The verified and self-built drivers must also agree on the checked path.
"$release" build-checked-locked "$pkg" "$out/package.seed.lock" > "$out/driver-checked.c"
"$out/package-c" build-checked-locked "$pkg" "$out/self.seed.lock" > "$out/self-checked.c"
cmp "$out/driver-checked.c" "$out/self-checked.c"
echo 'Both package drivers emitted identical runtime checks.'
