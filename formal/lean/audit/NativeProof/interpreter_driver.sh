#!/bin/sh
# Link against artifacts emitted by the selected locked Cargo invocation.
set -eu
extra=''
case ${1-} in
    --ukehi|--json|--sparse)
        [ "$#" = 4 ] || { echo "usage: $0 $1 CARGO_JSONL SOURCE OUTPUT" >&2; exit 2; }
        if [ "$1" = --sparse ]; then
            libs='ukehi makoto_front makoto_interp makoto_core'
            base=makoto_core
            extra='--cfg test'
        else
            libs='ukehi num_bigint'
            if [ "$1" = --json ]; then libs='ukehi num_bigint serde_json'; fi
            base=makoto_base
        fi
        shift
        artifacts=$1
        library() {
            jq -ser --arg name "$1" '
                [.[] | select(.reason=="compiler-artifact" and .target.name==$name)
                 | .filenames[] | select(endswith(".rlib"))] | last // error("missing " + $name)
            ' "$artifacts"
        }
        source=$2
        output=$3
        ;;
    *)
        [ "$#" = 3 ] || { echo "usage: $0 WORK SOURCE OUTPUT" >&2; exit 2; }
        area=$(CDPATH='' cd "$1" && pwd -P)
        source=$2
        output=$3
        . "$(dirname "$0")/probe.sh"
        (cd "$root" && cargo build --locked --offline -p makoto-interp -p makoto-validate \
            --message-format=json --target-dir "$area/target") > "$work/cargo.jsonl"
        libs='makoto_validate makoto_core makoto_interp serde_json'
        base=makoto_core
        ;;
esac
core=$(library "$base")
set -- rustc --edition=2021 -Dwarnings "$source" -o "$output" -L "dependency=${core%/*}" $extra
for lib in $libs; do
    file=$(library "$lib")
    set -- "$@" --extern "$lib=$file"
done
"$@"
