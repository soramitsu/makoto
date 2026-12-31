#!/bin/sh
# Check the original export snapshot first. Keep each compatibility
# experiment in a different directory and retain both verdicts.
set -eu
export LC_ALL=C
if [ "$#" != 2 ]; then
    echo "usage: $0 EXPORTED_LIBRARIES NEW_DIRECTORY" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../.." && pwd -P)
catalog=$(CDPATH='' cd "$1" && pwd -P)
parent=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)
out=$parent/$(basename "$2")
case "$out/" in
    "$catalog/"*|"$repo/libraries/"*|"$repo/std/"*|"$here/"*)
        echo 'Choose a fresh output directory outside the source trees.' >&2
        exit 2 ;;
esac
BIN=${BIN:-"$repo/target/toolchain"}
export BIN
pkg=$BIN/makoto-package
pins=$here/library-locks.tsv
exports=$repo/libraries/export-sources.toml
base=$out/original/makoto
libs=$base/libraries
layout=$repo/libraries/kasumi_client/layout/aa_kc_pad

# The export catalog pins complete trees. For repository sources use
# Kamotsu.toml and src only, including all specs and proof companions.
"$pkg" verify-catalog "$catalog" "$exports"
"$pkg" verify-tree "$layout" 1cbb02b81fbeaa9d2b55327173ce8be492fd86e50b8a102ec1dc9fa4d805fbc5 > /dev/null
mkdir "$out"
mkdir -p "$libs" "$base/std" "$out/locks"
while read -r origin name tree variant lock; do
    case "$name" in ''|*[!a-zA-Z_0-9]*) exit 1 ;; esac
    case "$origin" in
        export) [ ! -L "$catalog/$name" ] && [ "$tree" = - ] || exit 1
                cp -R "$catalog/$name" "$libs/$name"
                continue ;;
        local) group=libraries ;;
        std) group=std ;;
        *) exit 1 ;;
    esac
    from=$repo/$group/$name
    to=$base/$group/$name
    for path in "$from" "$from/Kamotsu.toml" "$from/src"; do
        if [ -L "$path" ]; then echo "Unexpected symlink $path" >&2; exit 1; fi
    done
    mkdir "$to"
    cp "$from/Kamotsu.toml" "$to/"
    cp -R "$from/src" "$to/"
    "$pkg" verify-tree "$to" "$tree" > /dev/null
done < "$pins"
"$pkg" verify-catalog "$libs" "$exports" > /dev/null

measure() {
    pin=$out/locks/$name.lock
    "$pkg" freeze "$out/$1" "$pin"
    if [ "$(cat "$pin")" != "makoto-seed/1 sha256:$lock" ]; then
        echo "Unexpected source identity for $1" >&2
        exit 1
    fi
    "$pkg" locked "$out/$1" "$pin" > "$out/resolved"
    "$pkg" source "$out/$1" > "$out/source"
    cmp "$out/source" "$out/resolved"
    printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$2" "$variant" "$lock" "$1" >> "$out/results.tsv"
}
printf 'package\toriginal\tresolved_with\tlock_sha256\tdirectory\n' > "$out/results.tsv"
original=0
refused=0
while read -r origin name tree variant lock; do
    group=libraries
    if [ "$origin" = std ]; then group=std; fi
    dir=original/makoto/$group/$name
    if [ "$variant" = original ]; then
        measure "$dir" locked
        original=$((original + 1))
    else
        status=0
        "$pkg" lock "$out/$dir" > "$out/refusal" 2> "$out/$name.log" || status=$?
        if [ "$status" != 1 ] || [ -s "$out/refusal" ]; then
            echo "Expected the original $name closure to be unavailable." >&2
            exit 1
        fi
        refused=$((refused + 1))
    fi
done < "$pins"
[ "$original" = 106 ] && [ "$refused" = 7 ] || exit 1
printf '%d original source locks matched, %d original closures refused.\n' "$original" "$refused"

sh "$here/zeroize.sh" "$libs" "$out/wipe" --consumers
sh "$here/locale-test.sh" "$libs" "$out/language"
cp -R "$libs" "$out/padding"
mkdir "$out/padding/kasumi_client/layout"
cp -R "$layout" "$out/padding/kasumi_client/layout/"
copies=0
while read -r origin name tree variant lock; do
    case "$variant" in
        original) continue ;;
        zeroize02) dir=wipe/$name ;;
        alternative) dir=language/makoto/libraries/$name ;;
        layout) dir=padding/$name ;;
        *) exit 1 ;;
    esac
    measure "$dir" refused
    copies=$((copies + 1))
done < "$pins"
[ "$copies" = 7 ]
printf '%d additional fixture locks matched. Results in %s/results.tsv\n' "$copies" "$out"
