#!/bin/sh
# Link against artifacts emitted by the selected locked Cargo invocation.
set -eu
extra=''
case ${1-} in
    --ukehi|--json|--sparse|--countdown|--guard|--accessor|--occurrences|--ledger|--parsed|--text|--linked|--evidence|\
    --ground-probe|--raw-probe|--ground-stock|--ground-cases|--raw-cases|--core-memory|--production)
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
            --text)
                libs='makoto_front makoto_validate ukehi'
                base=makoto_validate
                ;;
            --parsed)
                libs='makoto_front makoto_validate ukehi makoto_syntax makoto_core makoto_base serde_json'
                base=makoto_validate
                ;;
            --linked)
                libs='makoto_front makoto_validate ukehi makoto_core makoto_interp makoto_cgen serde_json'
                base=makoto_validate
                ;;
            --production)
                libs='makoto_front makoto_validate ukehi makoto_core serde_json'
                base=makoto_validate
                ;;
            --countdown) libs='makoto_core ukehi makoto_base makoto_validate' ;;
            --ledger) libs='ukehi makoto_core makoto_base makoto_front makoto_validate' ;;
            --guard|--occurrences) libs='ukehi makoto_core makoto_validate'; base=makoto_core ;;
            --ground-stock|--ground-cases) libs='ukehi makoto_front' ;;
            --raw-cases) libs='ukehi' ;;
            --accessor|--ground-probe|--raw-probe)
                libs='makoto_base makoto_core makoto_validate makoto_interp num_bigint num_traits serde serde_json'
                base=makoto_core
                case "$1" in
                    --accessor) extra='--crate-name ukehi_audit --crate-type=rlib' ;;
                    --ground-probe) extra='--crate-name ground_probe --crate-type=rlib' ;;
                    --raw-probe) extra='--crate-name raw_probe --crate-type=rlib' ;;
                esac
                ;;
        esac
        mode=$1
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
    case ${mode-}/$lib in
        --occurrences/ukehi) file="$PWD/libukehi_audit.rlib" ;;
        --ground-cases/ukehi) file="$PWD/libground_probe.rlib" ;;
        --raw-cases/ukehi) file="$PWD/libraw_probe.rlib" ;;
        *) file=$(library "$lib") ;;
    esac
    set -- "$@" --extern "$lib=$file"
done
"$@"
