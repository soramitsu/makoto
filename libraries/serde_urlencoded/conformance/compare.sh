#!/bin/sh
# Compare serde_urlencoded with the reference in this directory.
#   sh compare.sh [SEED [quick]]
# `quick` runs about a tenth of the random cases. BIN selects the Makoto tools.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
#
# The library needs the package niue_locale, which is outside this repository.
# The driver is built with this repository's own implementation of it in
# toolchain/maintainer/locale, once with and once without the contracts checked.
set -eu
export LC_ALL=C
seed=${1:-20261219}
scale=10
if [ "${2:-}" = quick ]; then scale=1; elif [ "$#" -gt 1 ]; then set -- 1 2 3; fi
case $seed in *[!0-9]*) set -- 1 2 3 ;; esac
if [ "$#" -gt 2 ]; then
    echo "usage: $0 [SEED [quick]]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
bin=${BIN:-"$root/target/toolchain"}
if [ ! -x "$bin/makoto-package" ]; then
    echo "There is no makoto-package in $bin." >&2
    exit 1
fi
bin=$(CDPATH='' cd "$bin" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-form.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
same() { # FILE DIGEST
    if [ "$(digest < "$work/$1")" != "$2" ]; then
        echo "The $1 differ from those of the pinned digest." >&2
        exit 1
    fi
}
gzip -dc "$here/cases/unicode.txt.gz" > "$work/unicode"
same unicode ffb053c8bc2aee87f71753f6fd9cb7b4dc3b03076131f7ebb1d3a7d6377474af
build() { # COMMAND PACKAGE NAME
    "$bin/makoto-package" "$1" "$2" > "$work/$3.c"
    set -- "$work/$3.c" -o "$work/$3"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@"
}
build build "$here/reference" reference
for part in forms text; do
    "$work/reference" "$part" known 0 1 "$work/unicode"
    for file in records answers; do
        "$work/reference" "$part" "$file" "$seed" "$scale" "$work/unicode" > "$work/$part-$file"
    done
done
if [ "$seed $scale" = "20261219 10" ]; then
    same forms-records 960a191d6813577513d5f4c6ac8b57349737cf61b066342ee462989869026e12
    same forms-answers 1c7f984e1403a56546d33f89949dcbddf17f3b9eb5e1b9cfe54aca20a32d63fd
    same text-records daf4e6d061ca0037420a00deb4bc5be28f038201e4161c02d5e454750e2d3f0d
    same text-answers c66cec241ca80d6378445240ef90f02ddd8cbcc97d3e52a9c772dcafac075825
fi
# The manifests name the packages relative to this layout.
libraries=$work/makoto/libraries
mkdir -p "$libraries" "$work/niue-payments/niue-makoto"
cp -R "$root/toolchain/maintainer/locale" "$work/niue-payments/niue-makoto/"
for name in url language_tags serde_urlencoded serde_urlencoded/conformance; do
    mkdir "$libraries/$name"
    cp -R "$root/libraries/$name/Kamotsu.toml" "$root/libraries/$name/src" "$libraries/$name/"
done
for mode in build build-checked; do
    build "$mode" "$libraries/serde_urlencoded/conformance" driver
    for part in forms text; do
        "$work/driver" < "$work/$part-records" > "$work/lines"
        if ! cmp -s "$work/$part-answers" "$work/lines"; then
            echo "$part, $mode: the library (>) and the reference (<) differ." >&2
            diff -a "$work/$part-answers" "$work/lines" | cut -c 1-300 | head -40 >&2
            exit 1
        fi
        echo "$part, $mode: $(wc -l < "$work/lines" | tr -d ' ') records agree."
    done
done
if head -c 3 "$work/text-records" | "$work/driver" > "$work/lines"; then
    echo "A cut record was accepted." >&2
    exit 1
fi
echo "A cut record was refused."
