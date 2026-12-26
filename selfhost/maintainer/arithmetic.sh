#!/bin/sh
# Exercise the two Makoto arithmetic CLIs in fresh local S0 packages.
# No changes to the checked-in kernel or to the bootstrap tools. The S0
# checker embedded in kamotsu keeps its original audited Core identity.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 MAKOTO_SEED NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
seed=$(command -v "$1")
out=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
data=$here/maintainer/arithmetic
installed=$(command -v "${KAMOTSU:-kamotsu}")
mkdir -p "$(dirname "$out")"
mkdir "$out"
src=$out/overlay
mkdir "$src"
cp -pL "$installed" "$out/kamotsu"
trap 'rm -f "$out/kamotsu" "$out/seed"' EXIT
trap 'exit 1' HUP INT TERM
cp -pL "$seed" "$out/seed"
cp "$here/../crates/kamotsu/src/native_proof/kernel.mkt" "$out/original.mkt"
cp "$out/original.mkt" "$src/kernel.mkt"
cp "$here/tools/files.mkt" "$here/tools/files.spec.mkt" "$src/"
for name in branches witness search prove direct; do
    cp "$here/tools/$name.mkt" "$src/"
done
for name in branches witness search; do
    cp "$here/tools/$name.spec.mkt" "$src/"
done
sha256() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1"); fi
    printf '%s\n' "${hash%% *}"
}

# Pin the two source images, then independently remove the added clauses
# and compare the remaining bytes with the exact repository kernel.
[ "$(sha256 "$out/original.mkt")" = eca2020b5c5cb5fcf299c909f361cdd05fe9f228cd6ba224b302d65f7226ce93 ] ||
    { echo "Kernel source changed. Review the arithmetic overlay before use." >&2; exit 1; }
patch -f -F 0 "$src/kernel.mkt" < "$data/kernel.patch"
[ "$(sha256 "$src/kernel.mkt")" = 127fab06799fb7fb888cfabca5c2803ed65b7a2c26f77b0184c72179c8281751 ] ||
    { echo "Unexpected annotated kernel source." >&2; exit 1; }
awk '
/^[[:space:]]*(requires|ensures|invariant|assert)[[:space:]]/ {next}
/^fn (add_at|add_product)\(.*\) -> bool$/ {pending=$0;next}
pending != "" && $0=="{" {print pending " {"; pending=""; next}
{print}
END {if (pending != "") exit 1}' "$src/kernel.mkt" > "$out/recovered.mkt"
cmp "$out/original.mkt" "$out/recovered.mkt"
echo 'Removing proof clauses restored the original kernel source.'

# Build a comparison executable from the exact unannotated source. This is
# an execution control only. Native releases below use the annotated copy.
for variant in original annotated; do
    kernel=$out/original.mkt
    if [ "$variant" = annotated ]; then kernel=$src/kernel.mkt; fi
    [ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
    sed '$d' "$kernel" > "$out/$variant-tests.mkt"
    cat "$here/tests/kernel.mkt" >> "$out/$variant-tests.mkt"
    "$out/seed" < "$out/$variant-tests.mkt" > "$out/$variant-tests.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$out/$variant-tests.c" -o "$out/$variant-tests"
    "$out/$variant-tests"
    printf 'Passed the arithmetic cases for %s kernel.\n' "$variant"
done
mkdir "$out/comparison"
cp "$src/direct.mkt" "$out/comparison/main.mkt"
cp "$src/branches.mkt" "$src/branches.spec.mkt" "$src/witness.mkt" "$src/witness.spec.mkt" "$out/comparison/"
sed '$d' "$out/original.mkt" >> "$out/comparison/branches.mkt"
sh "$here/input.sh" "$out/comparison" branches witness > "$out/comparison.mkt"
"$out/seed" < "$out/comparison.mkt" > "$out/comparison.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$out/comparison.c" -o "$out/direct-original"

for name in direct prove; do
    pkg=$out/$name
    mkdir "$pkg" "$pkg/src"
    cp "$data/$name-Kamotsu.toml" "$pkg/Kamotsu.toml"
    cp "$data/$name-Kotowari.toml" "$pkg/Kotowari.toml"
    cp "$src/$name.mkt" "$pkg/src/main.mkt"
    set -- branches witness
    if [ "$name" = prove ]; then set -- "$@" search files; fi
    for module do
        cp "$src/$module.mkt" "$src/$module.spec.mkt" "$pkg/src/"
    done
    sed '$d' "$src/kernel.mkt" >> "$pkg/src/branches.mkt"
done

tool=$out/kamotsu
for name in direct prove; do
    pkg=$out/$name
    release=$pkg/target/release/makoto_$name
    snapshot=$out/$name-first
    "$tool" --package "$pkg" proof-coverage --report "$out/$name.json"
    "$tool" --package "$pkg" test --native
    "$tool" --package "$pkg" build --release --native-proofs --unreviewed
    "$tool" --package "$pkg" verify --unreviewed "$release.ofuda" "$release" --policy "$pkg/Kotowari.toml"
    mkdir "$snapshot"
    cp "$release" "$release.ofuda" "$pkg/Kamotsu.lock" "$snapshot/"
    cp -R "$release.evidence" "$snapshot/"
    "$tool" --package "$pkg" build --release --locked --unreviewed
    cmp "$snapshot/Kamotsu.lock" "$pkg/Kamotsu.lock"
    cmp "$snapshot/makoto_$name" "$release"
    cmp "$snapshot/makoto_$name.ofuda" "$release.ofuda"
    diff -r "$snapshot/makoto_$name.evidence" "$release.evidence"
    printf 'Independently verified and reproduced %s with Ofuda %s\n' "$name" "$(basename "$(readlink "$pkg/target/release")")"
done
for verifier in "$out/direct-original" "$out/direct-first/makoto_direct"; do
    sh "$here/prove-test.sh" "$out/prove-first/makoto_prove" "$verifier"
    sh "$data/wire.sh" "$verifier"
done
echo 'Both unreviewed arithmetic packages passed. Graph and identity inputs remain external.'
