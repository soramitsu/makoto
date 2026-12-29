#!/usr/bin/env bash
# Check the countdown walk and admission policy, then replay each altered
# Lean lift to its designated first failing module.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(cd "$here/../../../.." && pwd -P)
data=$here/recursive_schemas
usage() { echo "usage: $0 [--repo PATH] [--write] [--mutations] [--lean PATH] [--lean-path PATH]"; }
lean=lean
paths=${LEAN_PATH:-}
write=false
mutations=false
while (( $# )); do
    case "$1" in
        --mutations) mutations=true; shift ;;
        --write) write=true; shift ;;
        --lean|--lean-path|--repo)
            [[ $# -ge 2 ]] || { usage >&2; exit 2; }
            case "$1" in
                --lean) lean=$2 ;;
                --lean-path) paths=$2 ;;
                --repo) repo=$2 ;;
            esac
            shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/recursive-schemas.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RECURSIVE_SCHEMAS:-} ]]; then
    cp -R "$data"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RECURSIVE_SCHEMAS=$work/target/debug/recursive_schemas
elif [[ $RECURSIVE_SCHEMAS != /* ]]; then RECURSIVE_SCHEMAS=$PWD/$RECURSIVE_SCHEMAS; fi
cp "$repo/crates/ukehi/src/countdown/descent.rs" "$work/descent.rs"
cp "$repo/crates/ukehi/src/countdown.rs" "$work/countdown.rs"
read_walk() {
    (cd "$work" && "$RECURSIVE_SCHEMAS" descent.rs countdown.rs \
        "$data/rules.json" "$data/source.lean.in" "$@")
}
read_walk check > "$work/0.lean"
if "$write"; then
    cp "$work/0.lean" "$here/RecursiveSchemasSource.lean"
elif ! cmp -s "$work/0.lean" "$here/RecursiveSchemasSource.lean"; then
    echo 'RecursiveSchemasSource.lean differs from the production countdown walk' >&2
    exit 1
fi
echo 'RecursiveSchemasSource.lean matches the production countdown walk'
if ! "$mutations"; then exit 0; fi
read_walk mutations "$data/changes.json" "$here/runner/linked.json"
chain=(RecursiveSchemasSource RecursiveSchemas RecursiveSchemaKeys RecursiveSchemaCalls
       RecursiveSchemaWalk RecursiveSchemaSound RecursiveSchemaDecl RecursiveSchemaProgram
       RecursiveSchemaModel RecursiveSchemaCorpus)

# Keep path precedence for the dependencies but never import a prebuilt
# module in the chain being tested. Resolve paths before changing directory.
if [[ $lean == */* && $lean != /* ]]; then lean=$PWD/$lean; fi
IFS=: read -r -a bases <<< "$paths"
paths=
deps=$work/deps
mkdir "$deps"
shopt -s nullglob
add_dependencies() {
    local file unit
    for file in "$1"/*.{olean,ilean}; do
        unit=${file##*/}
        if [[ -f $file && ! -L $deps/$unit ]]; then ln -s "$file" "$deps/$unit"; fi
    done
}
add_dependencies "$here"
for base in ${bases[@]+"${bases[@]}"}; do
    if [[ ! -d $base ]]; then continue; fi
    base=$(cd "$base" && pwd -P)
    paths=${paths:+$paths:}$base
    add_dependencies "$base/audit/NativeProof"
done
for unit in "${chain[@]}"; do rm -f "$deps/$unit".{olean,ilean}; done
for i in {0..12}; do
    target=
    if (( i )); then target=$(<"$work/$i.broken"); fi
    directory=$work/$i/audit/NativeProof
    mkdir -p "$work/$i/audit"
    cp -RP "$deps" "$directory"
    cp "$work/$i.lean" "$directory/RecursiveSchemasSource.lean"
    for name in "${chain[@]}"; do
        if [[ $name != RecursiveSchemasSource ]]; then cp "$here/$name.lean" "$directory/"; fi
        if (cd "$work/$i" && LEAN_PATH="$work/$i:$paths" "$lean" -DwarningAsError=true \
                -o "$directory/$name.olean" "$directory/$name.lean") >"$work/log" 2>&1; then
            if [[ $name == "$target" ]]; then
                echo "expected rejection in $name for $i.lean" >&2
                exit 1
            fi
        else
            line=$(sed -nE "s|^.*$name\\.lean:([0-9]+):[1-9][0-9]*: error(\\([^)]*\\))?:.*|\\1|p" "$work/log" | sed -n '1p')
            if [[ $name != "$target" || -z $line ]]; then
                cat "$work/log" >&2
                echo "$name failed unexpectedly for $i.lean" >&2
                exit 1
            fi
            echo "Mutation rejected by $name (line $line): $(<"$work/$i.edit")"
            break
        fi
    done
    if (( i == 0 )); then
        echo 'Unchanged production text: all recursive schema modules check'
    elif [[ $target != "$name" ]]; then
        echo "missing rejection for $i.lean" >&2
        exit 1
    fi
done
