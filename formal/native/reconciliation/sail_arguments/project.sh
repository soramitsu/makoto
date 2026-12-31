#!/bin/sh
# Internal stage for a private directory containing the authenticated
# instrs64.sail and armv9.c. Keep the two tables separate through Lean.
# A program that ends with status 0 and writes nothing has given no answer.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
dir=$1
dialect=${2:-0}
case $dialect in 0|1) ;; *) exit 2 ;; esac
tool() {
    dest=$dir/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
# written NAME FILE...: every file holds what the program NAME wrote.
written() {
    name=$1
    shift
    for file; do
        [ -s "$file" ] || { echo "no answer from $name" >&2; exit 1; }
    done
}
masks=${SAIL_MASKS:-$(tool sail_masks)}
reader=${SAIL_ARGUMENTS:-$(tool sail_arguments)}
graph=${HIDDEN_GRAPH:-$(tool hidden_graph)}
decoder=${DECODER_CONTROLS:-$(tool decoder_controls)}
groups='Reserved DataProcImm BranchExcSys LoadStore DataProcReg DataProcFPSIMD'
"$masks" table "$dir/instrs64.sail" >"$dir/masks"
written sail_masks "$dir/masks"
"$reader" source "$dir/instrs64.sail" "$dir/masks" >"$dir/source"
written sail_arguments "$dir/source"
"$reader" select "$dir/armv9.c" "$dir/instrs64.sail" "$dir/source" "$dir" "$dialect"
for group in $groups; do written sail_arguments "$dir/$group.c"; done
for group in $groups; do
    "$reader" group "$dir/$group.c" "$group" "$dir/source" "$dialect" >"$dir/$group.rows"
    written sail_arguments "$dir/$group.rows"
    "$reader" tests "$dir/$group.rows" >"$dir/guards"
    written sail_arguments "$dir/guards"
    "$graph" guards "$dir/guards" >"$dir/answers"
    written hidden_graph "$dir/answers"
    "$reader" pair "$group" "$dir/source" "$dir/$group.rows" "$dir/answers" >"$dir/$group.pair"
    written sail_arguments "$dir/$group.pair"
    "$decoder" table "$group" "$dir/$group.pair" >"$dir/Sail$group.lean"
    written decoder_controls "$dir/Sail$group.lean"
done
