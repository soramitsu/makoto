#!/bin/sh
# Assemble from current-sources.sh with --ports --local-locale --local-x25519.
# All package resolution and digest checks run in Makoto.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 STAGED_PORTS NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
export LC_ALL=C COPYFILE_DISABLE=1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../.." && pwd -P)
bin=${BIN:-$repo/target/toolchain}
driver=$bin/makoto-package
src=$(CDPATH='' cd "$1" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
kit=$out/makoto-libraries
mkdir "$kit"
test -x "$driver"
# The source manifest and reviewed Git and patch inventories travel with
# the kit. Independent conformance projects stay in the original exports.
test -f "$src/ports"
test -f "$src/locale.pin"
test -f "$src/original-x25519.toml" && test ! -L "$src/original-x25519.toml" || exit 1
find "$src/makoto" ! -type d ! -type f -print > "$out/nonregular"
if [ -s "$out/nonregular" ]; then
    echo "Expected a frozen source tree of regular files." >&2
    exit 1
fi
(cd "$src/makoto" && tar -cf "$out/source.tar" --exclude=conformance --exclude=tools --exclude=.gitignore libraries std locale)
tar -xf "$out/source.tar" -C "$kit"
rm "$out/source.tar"
# The package resolver authenticates this original generator blob
# without executing it. Omitting it would invalidate dependent locks.
mkdir -p "$kit/libraries/iroha_pasta/tools"
cp "$src/makoto/libraries/iroha_pasta/tools/vesta.wasm" "$kit/libraries/iroha_pasta/tools/"
for sub in kasumi_client/files norito_json/message; do
    mkdir "$kit/libraries/$sub"
    cp -R "$repo/libraries/$sub/Kamotsu.toml" "$repo/libraries/$sub/src" "$kit/libraries/$sub/"
done
for notes in "$repo"/libraries/*/NOTES.md; do
    name=${notes%/*}
    dest=$kit/libraries/${name##*/}
    if [ -d "$dest" ] && [ ! -e "$dest/NOTES.md" ]; then cp "$notes" "$dest/"; fi
done
cp "$repo/libraries/iroha_json/LICENSE" "$kit/libraries/iroha_json/"
cp "$repo/LICENSE" "$here/README.md" "$kit/"
cp "$src/pins" "$kit/revisions.txt"
cp "$src/ports" "$kit/patches.txt"
cp "$src/original-x25519.toml" "$kit/"
mkdir "$kit/locks"
# Preserve the original 113 source locks. The locale and four nested
# packages also have their own locks so every manifest is addressable.
for dir in "$kit"/libraries/* "$kit"/std/* "$kit/locale" \
    "$kit/libraries/kasumi_client/files" "$kit/libraries/norito_json/message" \
    "$kit/libraries/iroha_core_zk/enrollment" "$kit/libraries/kasumi_client/layout/aa_kc_pad"
do
    name=${dir##*/}
    lock=$kit/locks/$name
    test ! -e "$lock"
    case $dir in
        "$kit/locale") cp "$src/locale.pin" "$lock" ;;
        */iroha_core_zk/enrollment|*/layout/aa_kc_pad|*/kasumi_client/files|*/norito_json/message) "$driver" freeze "$dir" "$lock" ;;
        *) cp "$src/locks/$name" "$lock" ;;
    esac
    printf '%s\tlocks/%s\n' "${dir#"$kit/"}" "$name" >> "$kit/roots.tsv"
done
# Normalize executable bits so the Git-order tree identity is portable.
find "$kit" -type f -exec chmod 644 {} +

# Build a verifier independently from the checkout. Never take its source
# or expected tree identity from the directory under test.
checker=$out/checker
mkdir "$checker"
mkdir "$checker/src"
cp "$here/main.mkt" "$checker/src/"
for mod in tree resolver standard manifest digest files symbols tokens number emit lex; do
    origin=$repo/toolchain/tools
    if [ -f "$repo/toolchain/src/$mod.mkt" ]; then origin=$repo/toolchain/src; fi
    cp "$origin/$mod.mkt" "$origin/$mod.spec.mkt" "$checker/src/"
done
cat > "$checker/Kamotsu.toml" <<'TOML'
[package]
name = "library_kit"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
env = true
fs = true
alloc = true
TOML
cat > "$checker/Kotowari.toml" <<'TOML'
[capabilities]
allow = ["io", "env", "fs", "alloc"]

[policy]
allow_partial = false
TOML
"$driver" freeze "$checker" "$out/checker.lock"
"$driver" build-locked "$checker" "$out/checker.lock" > "$out/checker.c"
"${CC:-cc}" -std=c11 -Werror=return-type -O1 "$out/checker.c" -o "$out/verify-libraries"
"$out/verify-libraries" "$kit"

# Check the actual unpacked distribution before making the archive available.
tar -czf "$out/staged.tar.gz" -C "$out" makoto-libraries
mkdir "$out/recheck"
tar -xzf "$out/staged.tar.gz" -C "$out/recheck"
"$out/verify-libraries" "$out/recheck/makoto-libraries"
mv "$out/staged.tar.gz" "$out/makoto-libraries.tar.gz"
