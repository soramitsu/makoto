#!/bin/sh
# Publish a complete guard archive only after every proof family and
# both aggregate modules have replayed against one frozen image.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
driver=$native/release/failure_flow.sh
usage() {
    echo 'usage: guard_package.sh IMAGE CORE OUT [--mode MODE] [--proofs DIRECTORY]'
    echo 'modes: package, reload, bodies, normal, units, initial, updates, final, digest, sha-fixtures, text, frame'
    echo '--proofs is required only for bodies and normal'
}
bad() { usage >&2; exit 2; }
mode=package
proofs=''
n=$#
while [ "$n" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --mode=*) mode=${1#*=} ;;
        --proofs=*) proofs=${1#*=} ;;
        --mode|--proofs)
            [ "$n" -gt 1 ] || bad
            if [ "$1" = --mode ]; then mode=$2; else proofs=$2; fi
            shift
            n=$((n-1)) ;;
        -*) bad ;;
        *) set -- "$@" "$1" ;;
    esac
    shift
    n=$((n-1))
done
[ "$#" = 3 ] || bad
if [ "$mode" = bodies ] || [ "$mode" = normal ]; then
    [ -n "$proofs" ] || bad
    exec sh "$driver" --mode "$mode" "$@" "$proofs"
fi
[ -z "$proofs" ] || bad
case "$mode" in
    package) ;;
    reload|units|initial|updates|final|digest|sha-fixtures|text|frame)
        exec sh "$driver" --mode "$mode" "$@" ;;
    *) bad ;;
esac

mkdir -p "$3"
out=$(CDPATH='' cd -- "$3" && pwd -P)
work=$(mktemp -d "$out/.checking-XXXXXXXX")
pids=''
drain() {
    status=0
    for id in $pids; do
        wait "$id" || status=1
    done
    pids=''
    return "$status"
}
cleanup() {
    drain || :
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
cp "$1" "$work/image"
cp "$2" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# Reuse one build of the observers shared by multiple jobs.
MAKOTO_GUARD_ENTRIES=${MAKOTO_GUARD_ENTRIES:-$(literal_build release/guard_entries)}
MAKOTO_GUARD_OBSERVER=${MAKOTO_GUARD_OBSERVER:-$(literal_build release/guard_observer)}
MAKOTO_GUARD_GOALS=${MAKOTO_GUARD_GOALS:-$(literal_build release/guard_goals)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_LINKED_FLOW=${MAKOTO_LINKED_FLOW:-$(literal_build linked_flow)}
MAKOTO_RETURN_REPLAY=${MAKOTO_RETURN_REPLAY:-$(literal_build release/return_replay)}
MAKOTO_GUARD_WRITES=${MAKOTO_GUARD_WRITES:-$(literal_build release/guard_writes)}
MAKOTO_GUARD_UNITS=${MAKOTO_GUARD_UNITS:-$(literal_build release/guard_units)}
MAKOTO_GUARD_WINDOWS=${MAKOTO_GUARD_WINDOWS:-$(literal_build release/guard_windows)}
MAKOTO_INITIAL_EFFECTS=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
MAKOTO_SHA_WRAPPERS=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
export MAKOTO_GUARD_ENTRIES MAKOTO_GUARD_OBSERVER MAKOTO_GUARD_GOALS
export MAKOTO_IMAGE_READER MAKOTO_LINKED_FLOW MAKOTO_RETURN_REPLAY
export MAKOTO_GUARD_WRITES MAKOTO_GUARD_UNITS MAKOTO_GUARD_WINDOWS
export MAKOTO_INITIAL_EFFECTS MAKOTO_SHA_WRAPPERS

cd "$work"
ln -s "$release" release
mkdir proofs
"$MAKOTO_GUARD_ENTRIES" package-jobs >plan
running=0
while read -r group task; do
    sh "$driver" --mode "$task" image core "proofs/$group" </dev/null >/dev/null &
    pids="$pids $!"
    running=$((running+1))
    if [ "$running" = 3 ]; then drain; running=0; fi
done <plan
drain
sh "$driver" --mode bodies image core proofs/bodies proofs >/dev/null
sh "$driver" --mode normal image core proofs/normal proofs >/dev/null
name=proofs-${work##*.checking-}
printf '%s' "$name" >archive
"$MAKOTO_GUARD_ENTRIES" package-result >receipt
sed '1d' receipt >checked
cp checked proofs/guards.json
[ ! -e "$out/$name" ]
mv proofs "$out/$name"
mv checked "$out/guards.json"
head -n1 receipt
