#!/bin/sh
# Build only local Makoto sources. Never resolve a package from a run directory.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tools=${MAKOTO_TOOLS:-$root/target/toolchain}
name=${1:?expected reader or probe name}
out=${2:?expected new executable path}
test ! -e "$out" && test ! -L "$out" || exit 2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/receipt-build.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

case $name in
    seed|refill|push)
        test "$#" -eq 3
        # The reader has already authenticated the raw source. Also pin
        # the exact compiler input, including push's two standard modules.
        case $name in
            seed) digest=dbd9e555c9f23d36dd84efdba4e04aa6719a35d9b1fb3899237227f1f01a471b ;;
            refill) digest=760c4400253cad3991040aeac3842d34d6798790364a73b3dbe821135649e01d ;;
            push) digest=74c128b8082200a455efc10640528b5165fa4ab6d12701c60bc6b2a737734cab ;;
        esac
        if [ "$name" = push ]; then
            sh "$root/toolchain/maintainer/reference-input.sh" "$3" "$tmp/src" \
                file_buffer little_endian -- >"$tmp/input"
        else
            cp "$3" "$tmp/input"
        fi
        if command -v sha256sum >/dev/null; then sum=$(sha256sum <"$tmp/input")
        else sum=$(shasum -a 256 <"$tmp/input")
        fi
        if [ "${sum%% *}" != "$digest" ]; then
            echo "different $name interpreter input" >&2
            exit 1
        fi ;;
    seed_words|refill_words|capture_rows|measured_code|image|boundary_bindings)
        test "$#" -eq 2
        src=$here/$name
        if [ "$name" = image ]; then src=$here/../image; fi
        mkdir "$tmp/pkg"
        cp -R "$src/src" "$src/Kamotsu.toml" "$tmp/pkg/"
        case $name in
            seed_words|refill_words|capture_rows|measured_code)
                # The pinned resolver embeds an older snapshot reader whose
                # allocation checks rescan every prefix of a large trace.
                module=snapshot
                case $name in
                    capture_rows) extra=probe ;;
                    measured_code) extra=snapshot; module=file_snapshot ;;
                    *) extra= ;;
                esac
                for ext in mkt spec.mkt; do
                    cp "$root/std/file_snapshot.$ext" "$tmp/pkg/src/$module.$ext"
                done
                mv "$tmp/pkg/src/main.mkt" "$tmp/main.mkt"
                grep -Fxq 'use std::file_snapshot::read;' "$tmp/main.mkt"
                {
                    echo "mod $module;"
                    sed "s/^use std::file_snapshot::read;$/use $module::read;/" "$tmp/main.mkt"
                } >"$tmp/pkg/src/main.mkt"
                if [ -n "$extra" ]; then
                    mv "$tmp/pkg/src/$extra.mkt" "$tmp/$extra.mkt"
                    grep -Fq 'std::file_snapshot::read(' "$tmp/$extra.mkt"
                    sed "s/std::file_snapshot::read(/$module::read(/g" "$tmp/$extra.mkt" >"$tmp/pkg/src/$extra.mkt"
                fi ;;
            image)
                # The embedded library predates the sorted address lookup.
                for ext in mkt spec.mkt; do
                    cp "$root/std/word_search.$ext" "$tmp/pkg/src/word_search.$ext"
                done
                mv "$tmp/pkg/src/main.mkt" "$tmp/main.mkt"
                grep -Fq 'std::word_search::find_sorted64(' "$tmp/main.mkt"
                {
                    echo 'mod word_search;'
                    sed 's/std::word_search::/word_search::/g' "$tmp/main.mkt"
                } >"$tmp/pkg/src/main.mkt" ;;
        esac
        "$tools/makoto-package" lock "$tmp/pkg" >"$tmp/lock"
        "$tools/makoto-package" locked "$tmp/pkg" "$tmp/lock" >"$tmp/input" ;;
    *) exit 2 ;;
esac
"$tools/makoto-seed" <"$tmp/input" >"$tmp/program.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$tmp/program.c" -o "$out"
