#!/bin/sh
# Build the Makoto package driver, then let it resolve and compile its own
# package, the seed compiler, and the standalone verification tools.
set -eu
seed=${1:?expected a seed executable}
out=${2:?expected a scratch output directory}
pkg=${3:?expected frozen seed sources}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$out/tool-build
mkdir -p "$tmp"
prepare() {
    root=$tmp/$1
    mkdir "$root" "$root/src"
    cp "$here/tools/$1.mkt" "$root/src/main.mkt"
    cat > "$root/Kamotsu.toml" <<MANIFEST
[package]
name = "seed_$1"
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
    shift
    for name do
        origin=$here/tools
        if [ -f "$pkg/src/$name.mkt" ]; then origin=$pkg/src; fi
        cp "$origin/$name.mkt" "$root/src/"
        if [ -f "$origin/$name.spec.mkt" ]; then cp "$origin/$name.spec.mkt" "$root/src/"; fi
    done
}

prepare_verifier() {
    kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
    [ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
    prepare derive renderer resolver standard manifest symbols emit abstracted buffers algebra integers optional receipts intro focused observed projection selection countdown focus component ranges lower branches body declarations examples binding quantified claim logic reduce statement variant witness inventory bundle digest files number tokens lex compiler statements expr storage scan modules
    sed '$d' "$kernel" >> "$root/src/branches.mkt"
    sed '$d' "$kernel" >> "$root/src/focus.mkt"
}

# Make the installed verifier's source available to the same bootstrap
# after the temporary tool-build directory has been removed.
if [ "${4:-}" = --prepare-verifier ] && [ "$#" = 4 ]; then
    prepare_verifier
    exit 0
fi
[ "$#" = 3 ] || exit 2

host_build() {
    "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$1" -o "$2"
}

# The only manually framed tool is the first package driver. Check its
# independently discovered input and recompile it before installing it.
set -- compiler statements expr storage scan modules symbols tokens number emit lex
prepare package catalog tree resolver standard manifest digest files "$@"
"$here/input.sh" "$root/src" catalog tree resolver standard manifest digest files "$@" > "$tmp/initial"
"$seed" < "$tmp/initial" > "$tmp/package.c"
host_build "$tmp/package.c" "$out/makoto-package"
mv "$out/makoto-package" "$tmp/first"
"$tmp/first" freeze "$root" "$out/package.seed.lock"
"$tmp/first" lock "$root" > "$tmp/stdout.lock"
cmp "$tmp/stdout.lock" "$out/package.seed.lock"
"$tmp/first" locked "$root" "$out/package.seed.lock" > "$tmp/resolved"
cmp "$tmp/initial" "$tmp/resolved"
"$tmp/first" build-locked "$root" "$out/package.seed.lock" > "$tmp/again.c"
cmp "$tmp/package.c" "$tmp/again.c"
mv "$tmp/again.c" "$tmp/package.c"
host_build "$tmp/package.c" "$out/makoto-package"
cmp "$tmp/first" "$out/makoto-package"
echo 'The Makoto package driver rebuilt itself byte for byte.'

# Rebuild the actual seed via the manifest and the checked source lock.
driver=$out/makoto-package
"$driver" freeze "$pkg" "$out/compiler.seed.lock"
"$driver" build-locked "$pkg" "$out/compiler.seed.lock" > "$tmp/compiler.c"
cmp "$tmp/compiler.c" "$out/seed.c"
echo 'The locked package build reproduced the seed C.'

build_tool() {
    "$driver" freeze "$root" "$out/$1.seed.lock"
    "$driver" build-locked "$root" "$out/$1.seed.lock" > "$tmp/$1.c"
    host_build "$tmp/$1.c" "$out/makoto-$1"
}
# The strict driver also checks supported companion postconditions.
root=$tmp/checked
mkdir "$root"
cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$root/"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$pkg/src/main.mkt" > "$root/src/main.mkt"
build_tool checked
prepare integrity inventory bundle digest files lex
build_tool integrity
prepare claims binding claim logic reduce statement variant witness inventory bundle digest files lex
build_tool claims
prepare regenerate examples binding claim logic reduce statement variant witness inventory bundle digest files number tokens lex
build_tool examples
prepare_verifier
build_tool derive
prepare reissue search branches lower binding claim logic reduce statement variant witness bundle digest files
sed '$d' "$kernel" >> "$root/src/branches.mkt"
build_tool reissue
prepare legacy renderer resolver standard manifest digest files symbols tokens number emit lex
build_tool models
prepare replay witness
sed '$d' "$kernel" >> "$root/src/main.mkt"
build_tool replay
for item in graph direct prove audit source; do
    if [ "$item" = source ]; then
        prepare source execution ordering formula truncation sequence affine goals search branches witness resolver standard manifest digest files "$@"
    elif [ "$item" = audit ]; then
        prepare audit records search branches binding claim logic reduce statement variant witness inventory bundle digest files lex
    elif [ "$item" = prove ]; then
        prepare prove search branches witness files
    else
        prepare "$item" branches witness
    fi
    if [ "$item" = audit ]; then
        sh "$here/audit-kernel.sh" "$kernel" "$tmp/overlay"
        sed '$d' "$tmp/overlay/kernel.mkt" >> "$root/src/branches.mkt"
    else
        sed '$d' "$kernel" >> "$root/src/branches.mkt"
    fi
    build_tool "$item"
done
