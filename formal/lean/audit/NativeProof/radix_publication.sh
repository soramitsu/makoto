#!/usr/bin/env bash
# The observer supplies the actual Ukehi equations. Lean checks recognition,
# publication and the allowed assumptions for every observed declaration.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
repo=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() { echo "usage: $0 --package PATH [--mutations]"; }
package=''
mutations=false
while (( $# )); do
    case "$1" in
        --package) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; package=$2; shift ;;
        --package=*) package=${1#*=} ;;
        --mutations) mutations=true ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
[[ -n $package ]] || { usage >&2; exit 2; }
package=$(CDPATH='' cd "$package" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/radix-publication.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RADIX_PUBLICATION:-} ]]; then
    cp -R "$here/radix_publication"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RADIX_PUBLICATION=$work/target/debug/radix_publication
elif [[ $RADIX_PUBLICATION != /* ]]; then
    RADIX_PUBLICATION=$PWD/$RADIX_PUBLICATION
fi
mkdir "$work/MakotoPkg"
sh "$here/norito_radix.sh" --build-observer "$work"
(cd "$repo" && "$work/radix-adapter" "$package" "$work/MakotoPkg/Defs.lean" "$work/observed.json")
if [[ -n ${LEAN_PATH:-} ]]; then
    lean=$(command -v lean)
    checker=$(command -v leanchecker)
else
    lean=$(cd "$formal" && lake env which lean)
    checker=$(cd "$formal" && lake env which leanchecker)
fi
export PATH="${lean%/*}:$PATH"
export LEAN_PATH="$work:${LEAN_PATH:-$formal/.lake/build/lib/lean}"
cd "$work"
compile_defs() {
    "$lean" -Dlinter.unusedVariables=false -o MakotoPkg/Defs.olean MakotoPkg/Defs.lean
}
check() {
    "$lean" -DwarningAsError=true -o Publication.olean Publication.lean
}
reject() {
    if check > log 2>&1 || ! "$RADIX_PUBLICATION" check-error Publication.lean log; then
        cat log >&2
        echo "Expected $1 to fail after recognition" >&2
        exit 1
    fi
    echo "Publication rejected $1 with the syntax classifier unchanged."
}
cp MakotoPkg/Defs.lean original
"$RADIX_PUBLICATION" normal observed.json > Publication.lean
compile_defs
check
"$checker" Publication
if "$mutations"; then
    cp Publication.lean baseline
    "$RADIX_PUBLICATION" swap observed.json > swapped
    "$RADIX_PUBLICATION" guard observed.json > changed
    "$RADIX_PUBLICATION" default observed.json original > altered
    cp swapped Publication.lean
    reject 'swapped actual parameters'
    cp changed Publication.lean
    reject 'changed extra marked-domain predicate'
    cp baseline Publication.lean
    cp altered MakotoPkg/Defs.lean
    compile_defs
    reject 'changed emitted off-domain default'
fi
"$RADIX_PUBLICATION" summary observed.json original
