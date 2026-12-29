#!/usr/bin/env bash
# Stage the complete cache on its destination filesystem. Only publish it
# after the tool has checked every selected evidence object and made all links.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: historical_lean_candidates.sh --native FILE --old FILE --recent FILE --packages DIR --lean-sources DIR --cache NEW_DIR'
}
invalid() { usage >&2; exit 2; }
native=
previous=
recent=
packages=
sources=
cache=
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --native) native=$value ;;
        --old) previous=$value ;;
        --recent) recent=$value ;;
        --packages) packages=$value ;;
        --lean-sources) sources=$value ;;
        --cache) cache=${value%/} ;;
        *) invalid ;;
    esac
    shift
done
[[ -n $native && -n $previous && -n $recent && -n $packages && -n $sources && -n $cache ]] || invalid

check_unused() {
    if [[ -e $cache || -L $cache ]]; then
        printf 'Choose an unused candidate cache path %s\n' "$cache" >&2
        exit 1
    fi
}
evidence() {
    local archive=$1
    case ${archive##*/} in *.*) archive=${archive%.*} ;; esac
    printf '%s.evidence' "$archive"
}
check_unused
parent=$(dirname "$cache")
mkdir -p "$parent"
work=$(mktemp -d "$parent/.makoto-candidates.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${HISTORICAL_CANDIDATES:-} ]]; then
    mkdir "$work/tool"
    cp -R "$here/historical_candidates"/{src,Kamotsu.toml} "$work/tool/"
    "${KAMOTSU:-kamotsu}" --package "$work/tool" build >&2
    HISTORICAL_CANDIDATES=$work/tool/target/debug/historical_candidates
fi
mkdir "$work/cache"
"$HISTORICAL_CANDIDATES" "$native" "$previous" "$(evidence "$previous")" \
    "$recent" "$(evidence "$recent")" "$packages" "$sources" "$work/cache" > "$work/report"
check_unused
mv "$work/cache" "$cache"
cat "$work/report"
