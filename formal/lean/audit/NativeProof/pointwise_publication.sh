#!/usr/bin/env bash
# Lift actual observations of the obligation generator, then let Lean check the all-input equations.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
repo=$(CDPATH='' cd "$formal/../.." && pwd -P)
bench=$repo/examples/norito/benchmark
parallel=$formal/audit/parallel
package=$here/pointwise_publication
usage() {
    echo "usage: $0 [--case scalar|pair|guarded]... [--mutations] [--observer FILE] [--keep NEW_DIR]"
}
observer=''
keep=''
mutations=false
cases=()
while (( $# )); do
    case "$1" in
        --mutations) mutations=true ;;
        --observer|--keep|--case)
            [[ $# -ge 2 && -n $2 ]] || { usage >&2; exit 2; }
            case "$1" in
                --observer) observer=$2 ;;
                --keep) keep=$2 ;;
                --case) cases+=("$2") ;;
            esac
            shift ;;
        --observer=?*) observer=${1#*=} ;;
        --keep=?*) keep=${1#*=} ;;
        --case=*) cases+=("${1#*=}") ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
if (( ${#cases[@]} == 0 )); then cases=(scalar pair guarded); fi
maps=false
for name in "${cases[@]}"; do
    case "$name" in
        scalar|pair) maps=true ;;
        guarded) ;;
        *) usage >&2; exit 2 ;;
    esac
done
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pointwise-decls.XXXXXXXX")
scratch=$(CDPATH='' cd "$scratch" && pwd -P)
trap 'rm -r "$scratch"' EXIT
trap 'exit 1' HUP INT TERM
root=$scratch
if [[ -n $keep ]]; then
    mkdir -p "$(dirname "$keep")"
    mkdir "$keep"
    root=$(CDPATH='' cd "$keep" && pwd -P)
fi
build() {
    mkdir "$scratch/$2"
    cp -R "$1"/{Kamotsu.toml,src} "$scratch/$2/"
    "${KAMOTSU:-kamotsu}" --package "$scratch/$2" build >&2
}
if [[ -z ${POINTWISE_PUBLICATION:-} ]]; then
    build "$package" generator
    POINTWISE_PUBLICATION=$scratch/generator/target/debug/pointwise_publication
elif [[ $POINTWISE_PUBLICATION != /* ]]; then
    POINTWISE_PUBLICATION=$PWD/$POINTWISE_PUBLICATION
fi
if "$maps" && [[ -z ${PARALLEL_AUDIT:-} ]]; then
    build "$parallel" driver
    PARALLEL_AUDIT=$scratch/driver/target/debug/parallel_audit
elif "$maps" && [[ $PARALLEL_AUDIT != /* ]]; then
    PARALLEL_AUDIT=$PWD/$PARALLEL_AUDIT
fi
if [[ -z $observer ]]; then
    # tools.sh takes the checkout as $root and builds in $work.
    area=$root
    root=$repo
    work=$scratch
    . "$here/production/tools.sh"
    production_makotoc
    production_observer equations EQUATIONS
    root=$area
    observer=$here/production/pointwise.sh
elif [[ $observer != /* ]]; then observer=$PWD/$observer; fi
if [[ -n ${LEAN_PATH:-} ]]; then
    lean=$(command -v lean)
    checker=$(command -v leanchecker)
else
    lean=$(cd "$formal" && lake env which lean)
    checker=$(cd "$formal" && lake env which leanchecker)
fi
export PATH="${lean%/*}:$PATH"
compile() {
    "$lean" -DwarningAsError=true -Dlinter.unusedVariables=false -o "$1.olean" "$1.lean"
    "$checker" "${1//\//.}"
}
control() {
    local label=$1 witness
    "$POINTWISE_PUBLICATION" change "$label" "$scratch/original" > MakotoPkg/Defs.lean
    compile MakotoPkg/Defs
    "$POINTWISE_PUBLICATION" counter "$label" Publication.lean > Counterexample.lean
    compile Counterexample
    if "$lean" -DwarningAsError=true Publication.lean > "$scratch/log" 2>&1 ||
        ! witness=$("$POINTWISE_PUBLICATION" rejected "$label" "$scratch/log"); then
        cat "$scratch/log" >&2
        echo "Expected publication to reject $label" >&2
        exit 1
    fi
    echo "$name $label rejected; kernel confirmed differing output on $witness"
}
for name in "${cases[@]}"; do
    folder=$root/$name
    mkdir "$folder"
    if [[ $name == guarded ]]; then
        cp -R "$package/guarded" "$folder/package"
        edits=(guard default)
    else
        arity=1
        if [[ $name == pair ]]; then arity=2; fi
        mkdir -p "$folder/package/src"
        cp "$parallel/probe/manifest.toml" "$folder/package/Kamotsu.toml"
        "$PARALLEL_AUDIT" probe "$bench/map.mkt" "$bench/map.spec.mkt" "$arity" 0 > "$folder/package/src/main.mkt"
        edits=(multiplier one_round)
    fi
    mkdir "$folder/MakotoPkg"
    "$observer" "$folder/package" "$folder/MakotoPkg/Defs.lean" "$folder/observed.json"
    (
        cd "$folder"
        export LEAN_PATH="$folder:${LEAN_PATH:-$formal/.lake/build/lib/lean}"
        compile MakotoPkg/Defs
        "$POINTWISE_PUBLICATION" model "$name" observed.json "$package/header.lean.in" > Publication.lean
        compile Publication
        "$POINTWISE_PUBLICATION" summary "$name" MakotoPkg/Defs.lean
        if "$mutations"; then
            cp MakotoPkg/Defs.lean "$scratch/original"
            for edit in "${edits[@]}"; do control "$edit"; done
            cp "$scratch/original" MakotoPkg/Defs.lean
            compile MakotoPkg/Defs
            compile Publication
        fi
    )
done
