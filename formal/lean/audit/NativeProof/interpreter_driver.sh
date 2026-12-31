#!/bin/sh
# Compile one of the remaining Rust observers. Link against artifacts
# emitted by the selected locked Cargo invocation.
set -eu
extra=''
case ${1-} in
    --ukehi|--countdown|--guard|--accessor|--occurrences|--ledger|--parsed|--linked|--evidence|--core-memory) ;;
    *) echo "usage: $0 MODE CARGO_JSONL SOURCE OUTPUT" >&2; exit 2 ;;
esac
[ "$#" = 4 ] || { echo "usage: $0 $1 CARGO_JSONL SOURCE OUTPUT" >&2; exit 2; }
libs='ukehi num_bigint'
base=makoto_base
case "$1" in
    --core-memory)
        libs='makoto_core makoto_front makoto_interp'
        base=makoto_core
        extra='-Adead_code'
        ;;
    --evidence)
        libs='serde serde_json makoto_base'
        base=serde
        ;;
    --parsed)
        libs='makoto_front makoto_validate ukehi makoto_syntax makoto_core makoto_base serde_json'
        base=makoto_validate
        ;;
    --linked)
        libs='makoto_front makoto_validate ukehi makoto_core makoto_interp makoto_cgen serde_json'
        base=makoto_validate
        ;;
    --countdown) libs='makoto_core ukehi makoto_base makoto_validate' ;;
    --ledger) libs='ukehi makoto_core makoto_base makoto_front makoto_validate' ;;
    --guard|--occurrences) libs='ukehi makoto_core makoto_validate'; base=makoto_core ;;
    --accessor)
        libs='makoto_base makoto_core makoto_validate makoto_interp num_bigint num_traits serde serde_json'
        base=makoto_core
        extra='--crate-name ukehi_audit --crate-type=rlib'
        ;;
esac
mode=$1
artifacts=$2
source=$3
output=$4
library() {
    jq -ser --arg name "$1" '
        [.[] | select(.reason=="compiler-artifact" and .target.name==$name)
         | .filenames[] | select(endswith(".rlib"))] | last // error("missing " + $name)
    ' "$artifacts"
}
core=$(library "$base")
set -- rustc --edition=2021 -Dwarnings "$source" -o "$output" -L "dependency=${core%/*}" $extra
for lib in $libs; do
    case $mode/$lib in
        --occurrences/ukehi) file="$PWD/libukehi_audit.rlib" ;;
        *) file=$(library "$lib") ;;
    esac
    set -- "$@" --extern "$lib=$file"
done
"$@"
