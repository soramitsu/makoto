#!/bin/sh
# Compare p256 with archived answers of OpenSSL, a Python model and the p256
# crate.
#   sh compare.sh [LIBRARIES]
# LIBRARIES holds hmac, sha2 and zeroize. The default is this checkout's
# libraries directory. BIN selects the Makoto tools. SANITIZE=1 adds
# AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-p256.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Each case has a category, a command for the driver and the answer.
gzip -dc "$here/cases/ecdsa.gz" > "$work/cases"
if command -v sha256sum >/dev/null 2>&1; then sum=sha256sum; else sum='shasum -a 256'; fi
if [ "$($sum < "$work/cases" | cut -d ' ' -f 1)" != c9e832f7ed92c0dc396038237b393d91b7145f9a4ec6e42d799defa588287142 ]; then
    echo "The cases differ from the pinned digest." >&2
    exit 1
fi
cut -f 2 "$work/cases" > "$work/commands"
mkdir -p "$work/p256/conformance"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/p256/"
cp -R "$here/Kamotsu.toml" "$here/src" "$work/p256/conformance/"
for name in hmac sha2 zeroize; do
    mkdir "$work/$name"
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$work/$name/"
done
set -- -std=c11 -O2 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$work/p256/conformance" > "$work/driver.c"
    "${CC:-cc}" "$@" "$work/driver.c" -o "$work/driver"
    "$work/driver" < "$work/commands" > "$work/answers"
    paste "$work/cases" "$work/answers" | awk -F '\t' '
        { category = $1; sub("/.*", "", category); total[category]++ }
        $3 == $4 { agree[category]++; next }
        { bad++ }
        bad <= 20 { print "MISMATCH [" $1 "] " $2 ": expected " $3 ", got " $4 }
        END {
            for (category in total) printf "%-12s %5d of %5d agree\n", category, agree[category], total[category]
            print NR - bad " of " NR " cases agree"
            exit bad > 0 || NR != 12949
        }' > "$work/report" || { cat "$work/report"; exit 1; }
    echo "$build:"
    sort "$work/report"
done
