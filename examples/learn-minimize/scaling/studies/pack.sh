#!/bin/bash
# Bind an entire comparison (including rejected pilots) to the archived
# non-clock fields. Do not depend on row scheduling across worker pools.
# Paths and timing layouts retain their original sequence.
set -euo pipefail
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
study=$1 source_dir=$2 tmp=$3 pilot=${4-}
mkdir -p "$tmp"
: > "$tmp/ledger"
while read -r key kind args; do
    [ "$key" = "$study" ] || continue
    set -- $args
    case $kind in
        target) shift 3 ;;
        native) shift 2 ;;
    esac
    for name do
        dest=$tmp/$name.csv
        if [ "$kind" = pilot ]; then
            if [ -z "$pilot" ]; then continue; fi
            case "$pilot" in *.gz) gzip -cd < "$pilot" > "$dest" ;; *) cat "$pilot" > "$dest" ;; esac
        elif [ -f "$source_dir/$name.csv" ]; then
            cat "$source_dir/$name.csv" > "$dest"
        elif [ -f "$source_dir/$name.csv.gz" ]; then
            gzip -cd < "$source_dir/$name.csv.gz" > "$dest"
        else
            echo "$study missing $name.csv[.gz]" >&2
            exit 1
        fi
        # Normalize the host's CRLF before matching CSV fields.
        if grep -q $'\r$' "$dest"; then
            sed $'s/\r$//' "$dest" > "$dest.lf"
            mv "$dest.lf" "$dest"
        fi
        if [ "$kind" = paired ] || [ "$kind" = pilot ]; then
            # Keep the two versions adjacent within a repeat.
            { head -1 "$dest"; tail -n +2 "$dest" | sort -t, -k1,1n -k2,2n -k3,3n -k24,24n -k23,23r; } > "$dest.sorted"
            mv "$dest.sorted" "$dest"
        fi
        {
            echo "$kind $name"
            head -1 "$dest"
            case $kind in
                # Exact decimal spellings matter for the archived controls.
                paired|pilot|suite) tail -n +2 "$dest" | cut -d, -f1-10,12-17,19,21,23- | sort ;;
                native) tail -n +2 "$dest" | cut -d, -f1-5 | sort ;;
                target) tail -n +2 "$dest" | cut -d, -f1-7 | sort ;;
                loads|isolated) tail -n +2 "$dest" | cut -d, -f1 ;;
                paths|screen) tail -n +2 "$dest" ;;
                *) exit 1 ;;
            esac
        } >> "$tmp/ledger"
    done
done < "$here/inputs.txt"
[ -s "$tmp/ledger" ] || exit 1
shasum -a 256 < "$tmp/ledger" | cut -d' ' -f1
