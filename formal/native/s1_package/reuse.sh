#!/usr/bin/env bash
# The checked Makoto stage has already written every expected source.
# Lean objects are trusted only at the user's explicitly supplied roots.
set -euo pipefail
set -f
tree=$1
layers=$2
shift 2
(( $# )) || exit 2
while IFS= read -r layer; do
    for module in $layer; do
        file=${module//.//}
        selected=''
        for root in "$@"; do
            if [[ -f "$root/$file.lean" ]]; then
                cmp "$tree/$file.lean" "$root/$file.lean" || exit 1
                if [[ ! $selected ]]; then selected="$root/$file.olean"; fi
            fi
        done
        [[ $selected && -f $selected ]] || { echo "Missing checked parent $module" >&2; exit 1; }
        ln -s "$selected" "$tree/$file.olean"
    done
done <"$layers"
