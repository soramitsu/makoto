#!/bin/sh
# Put every error of one kind into the Core of the packages, one at a
# time, and compare the digests with the reference.
#   sh errors.sh PROGRAM KIND PACKAGE...
# An error is noticed if the digest differs, if the writer refuses or stops,
# or if the checker of Core rejects it, which the writer runs first. A line
# that begins with FAIL names an error that nothing noticed.
program=$1 kind=$2
shift 2
here=$(dirname "$0")
# The kinds are constants of errors.mkt.
number=$(sed -n "s/^const $kind: usize = \([0-9]*\);.*/\1/p" "$here/errors.mkt")
if [ -z "$number" ]; then echo "FAIL error $kind is unknown"; exit 0; fi
for package do
    found=$package.$kind
    : > "$found"
    first=0
    # The program stops at an error that leads outside a table. Go on with
    # the next one.
    until { echo "#error $number $first"; cat "$package.in"; } | "$program" 2>> "$found" > /dev/null; do
        last=$(sed -n 's/^place //p' "$found" | tail -n 1)
        if [ "${last:-0}" -lt "$first" ] || [ -z "$last" ]; then
            echo "FAIL error $kind cannot start in $(basename "$package")"
            break
        fi
        echo stopped >> "$found"
        first=$((last + 1))
    done
    echo "package $(basename "$package") $(cat "$package.digest")"
    cat "$found"
done | awk -v kind="$kind" -f "$here/errors.awk"
