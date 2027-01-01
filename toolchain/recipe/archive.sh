#!/bin/sh
# Collect the files that the `kamotsu` program carries (rc_archive.mkt).
#   archive.sh NEW_ARCHIVE [--stages FILE] SOURCE ...
# Each SOURCE is a path below the repository root that the program is built
# from. The sources and the carried files are listed with their SHA-256 in
# the member inventory.json. FILE becomes the member stages: a line for each
# program that this one starts, with its name and its SHA-256.
# MAKOTO_INVENTORY=FILE keeps the same list with a line for each file, its
# SHA-256 and its path (toolchain/package.sh).
set -eu
usage() { echo "usage: archive.sh NEW_ARCHIVE [--stages FILE] SOURCE ..." >&2; exit 2; }
[ "$#" -ge 2 ] || usage
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case "$1" in /*) out=$1 ;; *) out=$PWD/$1 ;; esac
shift
stages=
if [ "$1" = --stages ]; then
    [ "$#" -ge 3 ] || usage
    case "$2" in /*) stages=$2 ;; *) stages=$PWD/$2 ;; esac
    shift 2
fi
if [ -e "$out" ] || [ -L "$out" ]; then echo "archive.sh: $out exists" >&2; exit 2; fi
cd "$root"
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

hash_files() {
    # The sha256sum of Git for Windows writes a star before the name.
    if command -v sha256sum >/dev/null 2>&1; then xargs sha256sum
    else xargs shasum -a 256; fi | sed 's/^\([0-9a-f]\{64\}\) \*/\1  /'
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
# Their texts identify the inspectors of the Linux and Windows recipes.
for path in rc_elf.mkt rc_pe.mkt; do echo "recipe/$path toolchain/recipe/$path"; done >> "$tmp/recipe"
# The headers, runtime, services and import definitions of Windows programs.
for path in include/limits.h include/stdbool.h include/stddef.h include/stdint.h include/stdio.h include/stdlib.h include/string.h \
    kernel32.def runtime.c stack.S scheduler.h fs.h net.h services.c tls.h bridge.c crypto.c tls.c \
    services.def ntdll.def advapi32.def bcrypt.def shell32.def ws2_32.def provider-files.txt provider-imports.txt; do
    echo "windows/$path crates/makoto-cgen/src/recipe/windows/$path"
done >> "$tmp/recipe"
# The allocator's sources include each other by these relative names.
for part in src include; do
    find "crates/makoto-cgen/vendor/mimalloc/$part" -type f \( -name '*.c' -o -name '*.h' \) |
        sed "s#^crates/makoto-cgen/vendor/mimalloc/$part/\(.*\)#mimalloc/\1 &#"
done | sort > "$tmp/mimalloc"
find formal/lean/Makoto -name '*.lean' | sort | sed 's#^formal/lean/\(.*\)#lean/\1 &#' > "$tmp/lean"
# The verifier builds its Lean programs only from these sources. They are the
# files that toolchain/package.sh installs. Only a test reads ScreenTest.lean.
find formal/saniwa -name .lake -prune -o -type f ! -name ScreenTest.lean -print | sort | sed 's#^formal/saniwa/\(.*\)#lean/saniwa/\1 &#' >> "$tmp/lean"
# The text of the first two is part of the name of a receipt.
for path in ln_base.mkt ln_toolchain.mkt producer.sb; do echo "lean/$path toolchain/lean/$path"; done >> "$tmp/lean"
cat "$tmp/std" "$tmp/runtime" "$tmp/recipe" "$tmp/mimalloc" "$tmp/lean" | sort > "$tmp/carried"
# A checkout without one of these folders gives an empty list and no error.
for part in mimalloc lean/Makoto lean/saniwa; do
    grep -q "^$part/" "$tmp/carried" || { echo "archive.sh: no file to carry below $part/" >&2; exit 1; }
done
if [ -n "$(cut -d' ' -f1 "$tmp/carried" | uniq -d)" ]; then echo "archive.sh: two carried files have one name" >&2; exit 1; fi
if grep -q '[^A-Za-z0-9_./ -]' "$tmp/carried"; then echo "archive.sh: unsupported character in a path" >&2; exit 1; fi

{ for path do echo "$path"; done; cut -d' ' -f2 "$tmp/carried"; } | sort -u > "$tmp/sources"
# The list names the program on every machine, so its paths are those of the
# repository, and what only a test reads is not part of it.
if grep -E '^/|(^|/)\.\.?(/|$)|//|(^|/)tests/|_test\.mkt$' "$tmp/sources" > "$tmp/wrong"; then
    echo "archive.sh: not a source of the program: $(head -1 "$tmp/wrong")" >&2; exit 1
fi
while read -r path; do
    if [ ! -f "$path" ] || [ -L "$path" ]; then echo "archive.sh: missing $path" >&2; exit 1; fi
done < "$tmp/sources"
hash_files < "$tmp/sources" > "$tmp/hashes"
[ "$(wc -l < "$tmp/hashes")" -eq "$(wc -l < "$tmp/sources")" ]
# The hash comes first and never has a quote or a backslash.
sed 's/^\([0-9a-f]\{64\}\)  \(.*\)$/["\2","\1"]/' "$tmp/hashes" | paste -s -d, - | tr -d '\n' > "$tmp/list"
{ printf '['; cat "$tmp/list"; printf ']'; } > "$tmp/inventory.json"

# A few processes for all files, because one for each file takes minutes on a
# busy host. Every path has a directory, so none is the word `total`.
cut -d' ' -f2 "$tmp/carried" > "$tmp/paths"
xargs wc -c < "$tmp/paths" | awk '$2 != "total" { print $1, $2 }' > "$tmp/sizes"
{
    printf 'inventory.json %s\n' "$(($(wc -c < "$tmp/inventory.json")))"
    if [ -n "$stages" ]; then printf 'stages %s\n' "$(($(wc -c < "$stages")))"; fi
    awk 'NR == FNR { size[NR] = $1; path[NR] = $2; next }
        $2 != path[FNR] { bad = 1; exit } { print $1, size[FNR] } END { exit bad }' "$tmp/sizes" "$tmp/carried"
    echo
    cat "$tmp/inventory.json"
    if [ -n "$stages" ]; then cat "$stages"; fi
    xargs cat < "$tmp/paths"
} > "$tmp/archive"
if [ -n "${MAKOTO_INVENTORY:-}" ]; then cp "$tmp/hashes" "$MAKOTO_INVENTORY"; fi
mv "$tmp/archive" "$out"
