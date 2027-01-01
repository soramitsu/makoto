#!/bin/sh
# Check one immutable source assembly through the production compiler,
# including independent verification and a locked rebuild. Keep every
# generated lock, receipt and artifact outside the seed package.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 FROZEN_COMPILER_PACKAGE NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
seed=$1
out=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
installed=$(command -v "${KAMOTSU:-kamotsu}")
pkg=$out/integrity
mkdir -p "$(dirname "$out")"
mkdir "$out"
mkdir "$pkg" "$pkg/src"
cp "$here/tools/integrity.mkt" "$pkg/src/main.mkt"
for module in bundle inventory files digest; do
    cp "$here/tools/$module.mkt" "$here/tools/$module.spec.mkt" "$pkg/src/"
done
cp "$seed/src/lex.mkt" "$seed/src/lex.spec.mkt" "$pkg/src/"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "makoto_integrity"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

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

tool=$out/compiler/bin/kamotsu
trap 'rm -rf "$out/compiler"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/maintainer/compiler.sh" "$installed" "$out/compiler"
"$tool" --package "$pkg" proof-coverage --report "$out/coverage.json"
"$tool" --package "$pkg" test --native
"$tool" --package "$pkg" build --release --native-proofs --unreviewed
release=$pkg/target/release/makoto_integrity
"$tool" --package "$pkg" verify --unreviewed "$release.ofuda" "$release" --policy "$pkg/Kotowari.toml"
cp "$release" "$release.ofuda" "$pkg/Kamotsu.lock" "$out/"
cp -R "$release.evidence" "$out/"
"$tool" --package "$pkg" build --release --locked --unreviewed
cmp "$out/Kamotsu.lock" "$pkg/Kamotsu.lock"
cmp "$out/makoto_integrity" "$release"
cmp "$out/makoto_integrity.ofuda" "$release.ofuda"
diff -r "$out/makoto_integrity.evidence" "$release.evidence"
pin=$(basename "$(readlink "$pkg/target/release")")
printf 'Integrity tool independently verified and reproduced with Ofuda %s\n' "$pin"

# Exercise the exact S0 executable. The following checks bind bytes to the
# pinned receipt. The production verifier above checks source proofs.
sh "$here/bundle-test.sh" --native "$release"
"$release" "$release.ofuda" "$pin" "$release" "$release.evidence" "$pkg"
changed=$out/changed
mkdir "$changed"
cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$pkg/Kotowari.toml" "$changed/"
printf '\n' >> "$changed/src/main.mkt"
status=0
"$release" "$release.ofuda" "$pin" "$release" "$release.evidence" "$changed" > "$out/rejected.log" 2>&1 || status=$?
[ "$status" = 1 ] || { echo 'Expected changed source to fail the integrity check.' >&2; exit 1; }
grep -F 'Source inventory mismatch' "$out/rejected.log" >/dev/null
echo 'The native tool recognized its own pinned release and refused a changed source.'
