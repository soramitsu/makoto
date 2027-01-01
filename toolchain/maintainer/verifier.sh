#!/bin/sh
# Qualify the standalone statement or companion example checker from
# frozen Makoto inputs. Store every generated file under a new directory.
set -eu
if [ "$#" != 3 ]; then
    echo "usage: $0 claims|examples|audit|share FROZEN_COMPILER_PACKAGE NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
common='binding claim logic reduce statement variant witness inventory bundle digest files'
case $1 in
    claims) root=claims; extra=''; compiler='lex';;
    examples) root=regenerate; extra='examples'; compiler='number tokens lex';;
    audit) root=audit; extra='records search branches'; compiler='lex';;
    share) root=share; extra=''; compiler='tokens lex'; common=files;;
    *) echo 'expected claims, examples, audit or share' >&2; exit 2;;
esac
seed=$2
out=$3
name=makoto_$1
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
installed=$(command -v "${KAMOTSU:-kamotsu}")
pkg=$out/$1
mkdir -p "$(dirname "$out")"
mkdir "$out"
mkdir "$pkg" "$pkg/src"
cp "$here/tools/$root.mkt" "$pkg/src/main.mkt"
for module in $extra $common; do
    cp "$here/tools/$module.mkt" "$here/tools/$module.spec.mkt" "$pkg/src/"
done
for module in $compiler; do
    cp "$seed/src/$module.mkt" "$seed/src/$module.spec.mkt" "$pkg/src/"
done
if [ "$1" = audit ]; then
    sh "$here/audit-kernel.sh" "$here/../crates/kamotsu/src/native_proof/kernel.mkt" "$out/overlay"
    sed '$d' "$out/overlay/kernel.mkt" >> "$pkg/src/branches.mkt"
fi
cat > "$pkg/Kamotsu.toml" <<MANIFEST
[package]
name = "$name"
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
release=$pkg/target/release/$name
"$tool" --package "$pkg" verify --unreviewed "$release.ofuda" "$release" --policy "$pkg/Kotowari.toml"
cp "$release" "$release.ofuda" "$pkg/Kamotsu.lock" "$out/"
cp -R "$release.evidence" "$out/"
"$tool" --package "$pkg" build --release --locked --unreviewed
cmp "$out/Kamotsu.lock" "$pkg/Kamotsu.lock"
cmp "$out/$name" "$release"
cmp "$out/$name.ofuda" "$release.ofuda"
diff -r "$out/$name.evidence" "$release.evidence"
if [ "$1" = audit ]; then
    compiler=${MAKOTO_SEED:-$here/../target/toolchain/makoto-seed}
    if [ -x "$seed/target/release/makoto_seed" ]; then compiler=$seed/target/release/makoto_seed; fi
    sh "$here/bundle-test.sh" "$compiler" "$release"
else
    sh "$here/$1-test.sh" "$release"
fi
pin=$(basename "$(readlink "$pkg/target/release")")
printf '%s independently verified and reproduced with Ofuda %s\n' "$name" "$pin"
