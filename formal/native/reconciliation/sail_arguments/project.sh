#!/bin/sh
# Internal stage for a private directory containing the authenticated
# instrs64.sail and armv9.c. Keep the two tables separate through Lean.
set -eu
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
masks=${SAIL_MASKS:-$(tool sail_masks)}
reader=${SAIL_ARGUMENTS:-$(tool sail_arguments)}
graph=${HIDDEN_GRAPH:-$(tool hidden_graph)}
decoder=${DECODER_CONTROLS:-$(tool decoder_controls)}
"$masks" table "$dir/instrs64.sail" >"$dir/masks"
"$reader" source "$dir/instrs64.sail" "$dir/masks" >"$dir/source"
"$reader" select "$dir/armv9.c" "$dir/instrs64.sail" "$dir/source" "$dir" "$dialect"
for group in Reserved DataProcImm BranchExcSys LoadStore DataProcReg DataProcFPSIMD; do
    "$reader" group "$dir/$group.c" "$group" "$dir/source" "$dialect" >"$dir/$group.rows"
    "$reader" tests "$dir/$group.rows" >"$dir/guards"
    "$graph" guards "$dir/guards" >"$dir/answers"
    "$reader" pair "$group" "$dir/source" "$dir/$group.rows" "$dir/answers" >"$dir/$group.pair"
    "$decoder" table "$group" "$dir/$group.pair" >"$dir/Sail$group.lean"
done
