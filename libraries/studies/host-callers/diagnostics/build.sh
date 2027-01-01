#!/bin/sh
# Build one Makoto program of this directory with every contract checked.
# Header comments in the program select what it can reach:
#   // packages: NAME...        packages of the pinned export to link
#   // public: MODULE::NAME...  private items to make visible
#   // append: MODULE FILE      accessors to add after a module's source
#   // plain: MODULE...         modules to build without contracts (../plain.awk)
#   // model depth: N           calls a recursive contract may nest
# A program without a packages line has no dependency and needs no export.
# CHECKED=1 keeps the contracts of the plain modules, which can take hours.
set -eu
if [ "$#" -ne 3 ]; then
    echo "usage: $0 PROGRAM EXPORT|- OUTPUT" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../../target/toolchain"}
source=$here/$1.mkt
test -f "$source"
output=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-host-probe.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/tree/host_probe
mkdir -p "$root/src"
cp "$source" "$root/src/main.mkt"
sed -n 's/^mod \([a-z0-9_]*\);$/\1/p' "$source" | while read -r module; do
    cp "$here/$module.mkt" "$root/src/"
done
packages=$(sed -n 's|^// packages: ||p' "$source")
if [ -n "$packages" ]; then
    export=$(CDPATH='' cd "$2" && pwd -P)
    # Never write into the export. Its inventory is checked separately. The
    # compiler reads only the manifests and sources.
    for package in "$export"/*/; do
        copy=$work/tree/$(basename "$package")
        mkdir "$copy"
        cp "$package/Kamotsu.toml" "$copy/"
        cp -R "$package/src" "$copy/"
    done
    # These changes apply to the scratch copy only. Every other byte of a
    # module, including the contracts of one that is not plain, stays as it was.
    only_module() {
        set -- "$work"/tree/*/src/"$1.mkt"
        if [ "$#" -ne 1 ] || [ ! -f "$1" ]; then
            echo "Expected one such module in the export." >&2
            exit 1
        fi
        printf '%s\n' "$1"
    }
    sed -n 's|^// public: ||p' "$source" | tr ' ' '\n' | while read -r item; do
        file=$(only_module "${item%%::*}")
        name=${item#*::}
        pattern="^(fn|struct|enum|const) $name([^A-Za-z0-9_])"
        if [ "$(grep -Ec "$pattern" "$file")" != 1 ]; then
            echo "Expected one private declaration of $item." >&2
            exit 1
        fi
        sed -E "s/$pattern/pub \\1 $name\\2/" "$file" > "$work/widened"
        cp "$work/widened" "$file"
    done
    if [ "${CHECKED:-0}" != 1 ]; then
        sed -n 's|^// plain: ||p' "$source" | tr ' ' '\n' | while read -r module; do
            file=$(only_module "$module")
            for part in "$file" "${file%.mkt}.spec.mkt"; do
                awk -v steps=1 -f "$here/../plain.awk" "$part" > "$work/plain"
                cp "$work/plain" "$part"
            done
        done
    fi
    sed -n 's|^// append: ||p' "$source" | while read -r module accessors; do
        file=$(only_module "$module")
        cat "$here/$accessors.mkt" >> "$file"
    done
fi
{
    printf '[package]\nname = "host_probe"\nversion = "0.1.0"\nedition = "2027"\n\n'
    printf '[toolchain]\nmakoto = "0.2.0"\n\n[capabilities]\nio = true\n'
    for need in alloc env fs net rand time; do printf '%s = true\n' "$need"; done
    printf '\n[dependencies]\n'
    for name in $packages; do printf '%s = { path = "../%s" }\n' "$name" "$name"; done
} > "$root/Kamotsu.toml"
"$bin/makoto-package" build-checked "$root" > "$work/program.c"
set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types
depth=$(sed -n 's|^// model depth: ||p' "$source")
[ -z "$depth" ] || set -- "$@" "-DM_MODEL_DEPTH=$depth"
# TESTS=1 runs every linked test and example instead of main. It also
# writes their number to OUTPUT.tests.
if [ "${TESTS:-0}" = 1 ]; then
    set -- "$@" -DMAKOTO_TEST
fi
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
# Some exports reach the TLS client or BLS signatures. Their generated C
# calls OpenSSL and blst. MAKOTO_BLST_PREFIX names a directory with blst's
# include/blst.h, include/blst_aux.h and lib/libblst.a.
hosts=
if grep -q '^#include <blst.h>$' "$work/program.c"; then
    blst=${MAKOTO_BLST_PREFIX-}
    if [ -z "$blst" ]; then
        # ${name:?} exits 0 on macOS when a script has an EXIT trap.
        echo "This program needs MAKOTO_BLST_PREFIX." >&2
        exit 1
    fi
    hosts="-I$blst/include $blst/lib/libblst.a"
fi
if grep -q '^#include <openssl/' "$work/program.c"; then
    hosts="$hosts $(pkg-config --cflags --libs openssl)"
fi
# shellcheck disable=SC2086
"${CC:-cc}" "$@" "$work/program.c" -o "$work/program" $hosts
if [ "${TESTS:-0}" = 1 ]; then
    # Count the linked tests and examples, and the examples that take or
    # return a fixed array through a reference. A test build omits those.
    "$bin/makoto-package" source "$root" > "$work/source.mkt"
    tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
    examples=$(grep -c '^example ' "$work/source.mkt" || :)
    omitted=$(grep -c '^#error unsupported Makoto example' "$work/program.c" || :)
    printf '%s tests and %s examples held, %s examples omitted\n' \
        "$tests" "$((examples - omitted))" "$omitted" > "$output.tests"
fi
cp "$work/program" "$output"
