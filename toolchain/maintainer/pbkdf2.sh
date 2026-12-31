#!/bin/sh
# Isolate the missing SHA-512 API extensions. Keep the published library
# graph, the original resolver verdict and all of the original tests.
set -eu
export LC_ALL=C
if [ "$#" != 2 ]; then
    echo "usage: $0 EXPORTED_LIBRARIES NEW_DIRECTORY" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../.." && pwd -P)
bin=${BIN:-"$repo/target/toolchain"}
pkg=$bin/makoto-package
catalog=$(CDPATH='' cd "$1" && pwd -P)
parent=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)
out=$parent/$(basename "$2")
case "$out/" in
    "$catalog/"*|"$repo/libraries/"*|"$here/"*)
        echo 'Choose a new output directory outside the source trees.' >&2
        exit 2 ;;
esac
src=$repo/libraries/pbkdf2
probe=conformance/lengths
original=$out/original
fixture=$out/compatibility
mkdir "$out"
mkdir "$original" "$fixture"

# The two exports are pinned in libraries/export-sources.toml. For the
# local library and driver, pin Kamotsu.toml and src in their entirety.
copy_local() {
    for part in "$1" "$1/src" "$1/Kamotsu.toml"; do
        if [ -L "$part" ]; then echo "Unexpected symlink $part" >&2; exit 1; fi
    done
    mkdir -p "$2"
    cp "$1/Kamotsu.toml" "$2/"
    cp -R "$1/src" "$2/"
    "$pkg" verify-tree "$2" "$3" > /dev/null
}
copy_local "$src" "$original/pbkdf2" ee5fc0c4967444e58832d27614d4694392c768b9d46dd58ebdf20f2ff2f86c57
copy_local "$src/$probe" "$original/pbkdf2/$probe" 9c202872bc69c7c25335e20e4d0fbf6d5741ff9b41dc6e6518dce56faa75ac64
for lib in hmac sha2; do
    [ ! -L "$catalog/$lib" ]
    cp -R "$catalog/$lib" "$original/$lib"
done
"$pkg" verify-tree "$original/hmac" dbb9b81e4387147911ec0c85428affa35262367629fd5715f6637d5a9cdddd2a > /dev/null
"$pkg" verify-tree "$original/sha2" b4153ac4bc63ea96350cb928f7e7995b7d7ea1d9438fb9adbf838050c026564a > /dev/null

snapshot() {
    "$pkg" freeze "$1" "$out/$2.lock"
    [ "$(cat "$out/$2.lock")" = "makoto-seed/1 sha256:$3" ]
    "$pkg" locked "$1" "$out/$2.lock" > "$out/$2.input"
}
snapshot "$original/pbkdf2" published 37fb25fefcfaec6c709e0456dad2ac5582bf08719ac2cacd051c66c976456198
code=0
"$bin/makoto-seed" < "$out/published.input" > "$out/published.c" 2> "$out/published.log" || code=$?
[ "$code" = 1 ]
grep -q 'hmac_sha512::new' "$out/published.log"
echo 'The published closure resolves but lacks hmac_sha512::new.'

cp -R "$original/sha2" "$original/hmac" "$original/pbkdf2" "$fixture/"
sed 's/modules = \["hmac"\]/modules = ["hmac", "hmac_sha512"]/' "$original/hmac/Kamotsu.toml" > "$fixture/hmac/Kamotsu.toml"
for suffix in mkt spec.mkt; do
    cp "$here/pbkdf2/hmac_sha512.$suffix" "$fixture/hmac/src/"
    cat "$here/pbkdf2/sha512.$suffix" >> "$fixture/sha2/src/sha512.$suffix"
done
# A lock for the original graph must never authorize the new modules.
code=0
"$pkg" locked "$fixture/pbkdf2" "$out/published.lock" > "$out/stale" 2> "$out/stale.log" || code=$?
[ "$code" = 1 ] && [ ! -s "$out/stale" ] || exit 1
snapshot "$fixture/pbkdf2" library bf45eba6bb4385dd81ef35325150ea755fae5f0fd8374c81c024b2c946daa750
snapshot "$fixture/pbkdf2/$probe" lengths c8962e6bff773de5d7b54f3db0ffc2a5f4d1c2fdea9d2929fad2d9c9b85e19cd
[ "$(grep -c '^#\[test\]' "$out/library.input")" -eq 10 ]

for mode in seed checked; do
    path=$out/$mode
    mkdir "$path" "$path/results"
    "$bin/makoto-$mode" < "$out/library.input" > "$path/library.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$path/library.c" -o "$path/library"
    "$path/library" </dev/null
    "$bin/makoto-$mode" < "$out/lengths.input" > "$path/lengths.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$path/lengths.c" -o "$path/lengths"
    "$path/lengths" </dev/null > "$path/results/lines"
    [ "$(wc -l < "$path/results/lines")" -eq 303 ]
    "$pkg" verify-tree "$path/results" 828fdd299a8e1d18ffcb518b995d98552491cd83b31dd26f5568cfa6fbbaf1c6 > /dev/null
    echo "$mode passed the separate compatibility closure (10 tests and 303 PBKDF2 records)"
done
cmp "$out/seed/results/lines" "$out/checked/results/lines"
