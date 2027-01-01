#!/bin/sh
# Compare the conformance records of four trials with recorded results.
#   compare.sh [TRIAL ...]
# The trials are base64, hex, hmac and polyval. Each conformance program prints
# its records and this script checks their number and SHA-256. README.md names
# the source of each digest. Never take one from the output of a trial. BIN
# names the toolchain directory. SOURCES may name a directory that already
# holds each trial exported as TRIAL/TRIAL.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
[ "$#" -gt 0 ] || set -- base64 hex hmac polyval
for trial do
    case $trial in base64|hex|hmac|polyval) ;; *) echo "compare.sh: no records for $trial" >&2; exit 2 ;; esac
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
digest() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1; }
same() {
    count=$(wc -l < "$2" | tr -d ' ')
    found=$(digest < "$2")
    [ "$count $found" = "$3 $4" ] || { echo "compare.sh: $1 differs from the recorded results ($count $found)" >&2; exit 1; }
}
for trial do
    if [ -n "${SOURCES:-}" ]; then sources=$SOURCES/$trial
    else
        sources=$tmp/$trial
        "${PYTHON:-python3}" -B "$here/export.py" "$trial" "$sources"
    fi
    # The toolchain has a built-in print_bytes. A program with its own function of
    # that name gets another name for it in a private copy. Nothing else changes.
    copy=$tmp/$trial-copy
    cp -R "$sources" "$copy"
    main=$copy/$trial/conformance/src/main.mkt
    if grep -q '^fn print_bytes(' "$main"; then
        if grep -q 'print_record' "$main"; then echo "compare.sh: $trial already uses print_record" >&2; exit 1; fi
        sed 's/print_bytes(/print_record(/g' "$main" > "$tmp/main"
        cp "$tmp/main" "$main"
    fi
    sh "$here/../program.sh" "$copy/$trial/conformance" "$tmp/$trial-program"
    records=$tmp/$trial-records
    if [ "$trial" = polyval ]; then
        # The program prints the batch whose number it reads.
        batch=0
        while [ "$batch" -lt 25 ]; do
            # shellcheck disable=SC2059
            printf "\\$(printf %03o "$batch")" | "$tmp/$trial-program"
            batch=$((batch + 1))
        done > "$records"
    else "$tmp/$trial-program" > "$records" < /dev/null
    fi
    case $trial in
        base64) same base64 "$records" 9674 2553fcf44a27c91a08dcf0eda3e9c2ed1931dd62d33ef4fc9915daa9389ddbe6 ;;
        hex) same hex "$records" 264 3310f9c5ff0181e1b030c898213d821f8b1315ba9c42b850b1db5e30b7385608 ;;
        hmac) same hmac "$records" 174 702ad7bc2ca67207214132466a4bb28cf39a254246993873de3d310452494ade ;;
        polyval)
            sed '$d' "$records" > "$tmp/rust"
            same "polyval against Rust" "$tmp/rust" 384 616eca78033a8db473c71b85f6635b0d0334ed6baa0ac9a0bdb9754f6b48653c
            same polyval "$records" 385 c93b51ed52cf7e1bf46a99d02bff3b261cad538403df9326461129f6458bbea6 ;;
    esac
    echo "$trial matched $(wc -l < "$records" | tr -d ' ') recorded results"
done
