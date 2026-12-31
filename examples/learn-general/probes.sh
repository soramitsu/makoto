#!/bin/sh
# Learn every preview from 32 fixed inputs, from 32 inputs chosen one at a
# time, and from all of them. Every published function runs on all inputs.
# probes.sh
set -eu
[ "$#" -eq 0 ] || { echo 'usage: probes.sh' >&2; exit 2; }
example=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$example/fits.sh"

# Two functions at a time.
for pair in 'exposure contrast' 'meter calibration'; do
    for module in $pair; do
        fit "$module" "$module-fixed" --samples 32 || echo $? > "$tmp/$module-fixed.status" & jobs="$jobs $!"
        fit "$module" "$module-chosen" --probes 32 || echo $? > "$tmp/$module-chosen.status" & jobs="$jobs $!"
        fit "$module" "$module-all" || echo $? > "$tmp/$module-all.status" & jobs="$jobs $!"
    done
    finish
done
for module in exposure contrast meter calibration; do
    for way in fixed chosen all; do
        case=$module-$way
        if [ -e "$tmp/$case" ]; then echo "$module, $way: $(outcome "$case")"; continue; fi
        # Only the bands may be missed, and only by the fixed inputs.
        if [ "$case" != exposure-fixed ] || [ "$(cat "$tmp/$case.status")" != 1 ] ||
            ! grep -q 'breaks the contract of exposure::preview' "$tmp/$case.log"; then
            cat "$tmp/$case.log" >&2
            exit 1
        fi
        echo "$module, $way: no model keeps the contract"
    done
done
