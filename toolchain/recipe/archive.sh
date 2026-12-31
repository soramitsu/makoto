#!/bin/sh
# Collect the files that the `kamotsu` program carries (rc_archive.mkt).
#   archive.sh NEW_ARCHIVE SOURCE ...
# Each SOURCE is a path below the repository root that the program is built
# from. The sources and the carried files are listed with their SHA-256 in
# the member inventory.json.
set -eu
[ "$#" -ge 2 ] || { echo "usage: archive.sh NEW_ARCHIVE SOURCE ..." >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case "$1" in /*) out=$1 ;; *) out=$PWD/$1 ;; esac
shift
if [ -e "$out" ] || [ -L "$out" ]; then echo "archive.sh: $out exists" >&2; exit 2; fi
cd "$root"
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

hash_files() {
    if command -v sha256sum >/dev/null 2>&1; then xargs sha256sum
    else xargs shasum -a 256; fi
}

# NAME PATH of every carried file. The packages of the standard library
# keep their modules under one flat name.
for path in std/*.mkt std/*/src/*.mkt; do
    case "$path" in std/*/src/*)
        case "$path" in std/text/*|std/collections/*|std/uint/*|std/bigint/*) ;; *) continue ;; esac ;;
    esac
    echo "std/${path##*/} $path"
done > "$tmp/std"
for path in crates/makoto-cgen/src/*.c crates/makoto-cgen/src/*.h crates/makoto-cgen/src/*.S; do
    echo "runtime/${path##*/} $path"
done > "$tmp/runtime"
for path in unix-provider-options.txt unix-providers-qualified.txt macos-provider-imports.txt windows/providers.json; do
    echo "recipe/${path##*/} crates/makoto-cgen/src/recipe/$path"
done > "$tmp/recipe"
# Its text identifies the inspector of a Linux recipe.
echo "recipe/rc_elf.mkt toolchain/recipe/rc_elf.mkt" >> "$tmp/recipe"
# The allocator's sources include each other by these relative names.
for part in src include; do
    find "crates/makoto-cgen/vendor/mimalloc/$part" -type f \( -name '*.c' -o -name '*.h' \) |
        sed "s#^crates/makoto-cgen/vendor/mimalloc/$part/\(.*\)#mimalloc/\1 &#"
done | sort > "$tmp/mimalloc"
find formal/lean/Makoto -name '*.lean' | sort | sed 's#^formal/lean/\(.*\)#lean/\1 &#' > "$tmp/lean"
cat "$tmp/std" "$tmp/runtime" "$tmp/recipe" "$tmp/mimalloc" "$tmp/lean" | sort > "$tmp/carried"
if [ -n "$(cut -d' ' -f1 "$tmp/carried" | uniq -d)" ]; then echo "archive.sh: two carried files have one name" >&2; exit 1; fi
if grep -q '[^A-Za-z0-9_./ -]' "$tmp/carried"; then echo "archive.sh: unsupported character in a path" >&2; exit 1; fi

{ for path do echo "$path"; done; cut -d' ' -f2 "$tmp/carried"; } | sort -u > "$tmp/sources"
while read -r path; do
    if [ ! -f "$path" ] || [ -L "$path" ]; then echo "archive.sh: missing $path" >&2; exit 1; fi
done < "$tmp/sources"
hash_files < "$tmp/sources" > "$tmp/hashes"
[ "$(wc -l < "$tmp/hashes")" -eq "$(wc -l < "$tmp/sources")" ]
# The hash comes first and never has a quote or a backslash.
sed 's/^\([0-9a-f]\{64\}\)  \(.*\)$/["\2","\1"]/' "$tmp/hashes" | paste -s -d, - | tr -d '\n' > "$tmp/list"
{ printf '['; cat "$tmp/list"; printf ']'; } > "$tmp/inventory.json"

{
    printf 'inventory.json %s\n' "$(($(wc -c < "$tmp/inventory.json")))"
    cat "$tmp/inventory.json"
    while read -r name path; do
        printf '%s %s\n' "$name" "$(($(wc -c < "$path")))"
        cat "$path"
    done < "$tmp/carried"
} > "$tmp/archive"
mv "$tmp/archive" "$out"
