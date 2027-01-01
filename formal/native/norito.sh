#!/bin/sh
# Reproduce the checked Darwin image and replay the adjacent source proof
# before collecting independent observations for the native inventory.
set -eu
umask 077
native=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$native/../.." && pwd -P)
package=$root/libraries/norito
usage() {
    cat <<'USAGE'
usage: norito.sh build --out DIR [--compiler EXE] [--ofuda FILE] [--artifact FILE]
       norito.sh verify --image DYLIB --out DIR [build options] [--kamotsu EXE]
           [--policy FILE --reviews DIR] [--benchmark-image EXE [--benchmark-log FILE]]
           [--replay-core FILE] [--replay-frame DIR] [--replay-native-a2 FILE]
           [--require-entries] [--require-complete]
USAGE
}
case ${1-} in
    -h|--help) usage; exit 0 ;;
    build|verify) action=$1; shift ;;
    *) usage >&2; exit 2 ;;
esac
case ${1-} in -h|--help) usage; exit 0 ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/norito-machine.XXXXXXXX")
stage=
pending=
cleanup() {
    if [ -n "$pending" ]; then rm -f "$pending"; fi
    if [ -n "$stage" ]; then rm -rf "$stage"; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
here=$native/saniwa
# shellcheck source=saniwa/readers.sh
. "$here/readers.sh"
driver=${MAKOTO_CHECKED_REPLAY:-$(build_reader checked_replay)}
job=$work/job
mkdir "$job"
if ! "$driver" options "$action" "$@" >"$job/options"; then usage >&2; exit 2; fi
arg() { jq -er --arg key "$1" --arg default "${2-}" '.[$key] // $default' "$job/options"; }
installed() {
    found=$(command -v "$1") || { echo "missing $2" >&2; return 1; }
    realpath "$found"
}
compiler=$(arg compiler "${MAKOTOC:-makotoc}")
ofuda=$(arg ofuda "$package/target/release/norito.ofuda")
artifact=$(arg artifact "$package/target/release/norito")
compiler=$(installed "$compiler" makotoc)
ofuda=$(realpath "$ofuda")
artifact=$(realpath "$artifact")
out=$(arg out)
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
link_library() {
    sh "$native/linked_library.sh" --compiler "$compiler" --package "$package" \
        --ofuda "$ofuda" --artifact "$artifact" --out "$1" >"$job/build"
}
if [ "$action" = build ]; then
    link_library "$out"
    "$driver" pretty "$job/build"
    exit
fi
image=$(arg image)
verifier=$(arg kamotsu "${KAMOTSU:-kamotsu}")
verifier=$(installed "$verifier" kamotsu)
cp -- "$image" "$job/candidate.dylib"
mkdir "$job/source"
cp -- "$artifact" "$job/source/norito.core"
cp -- "$ofuda" "$job/source/norito.ofuda"
base=${ofuda##*/}
cp -RP -- "${ofuda%/*}/${base%.*}.evidence" "$job/source/norito.evidence"
artifact=$job/source/norito.core
ofuda=$job/source/norito.ofuda
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
export MAKOTO_IMAGE_READER
link_library "$job/rebuild"
cmp -s "$job/candidate.dylib" "$job/rebuild/library.dylib" || {
    echo 'linked image differs from rebuild' >&2
    exit 1
}
policy=$(arg policy)
set --
if [ -n "$policy" ]; then
    reviews=$(arg reviews)
    set -- --policy "$policy" --reviews "$reviews"
fi
if ! KAMOTSU_JOBS=${KAMOTSU_JOBS:-10} "$verifier" --package "$package" verify "$ofuda" "$artifact" "$@" \
    >"$job/source-replay.log" 2>&1; then
    cat "$job/source-replay.log" >&2
    exit 1
fi
sources=${MAKOTO_PROOF_SOURCES:-$(build_reader proof_sources)}
inventory=${MAKOTO_INVENTORY:-$(build_reader inventory)}
"$sources" checked "$root" >"$job/before"
"$MAKOTO_IMAGE_READER" index "$job/candidate.dylib" >"$job/index.json"
"$MAKOTO_IMAGE_READER" entries "$job/candidate.dylib" "$artifact" >"$job/entries"
sh "$native/checked_workers/run.sh" "$job"
"$sources" checked "$root" >"$job/after"
(cd "$native/../lean" && lean --version) >"$job/lean-version"
log=$(arg benchmark-log)

cd "$job"
"$driver" prepare
"$inventory" suite packet candidate.dylib details "$artifact" >inventory.json
stage=$(mktemp -d "$out/proofs-XXXXXXXX")
for folder in */; do
    case $folder in rebuild/|source/) continue ;; esac
    mv "${folder%/}" "$stage/"
done
cp rebuild/library.core.json rebuild/library.dylib rebuild/build.json "$stage/"
cp "$ofuda" "$artifact" source-replay.log native-checks.log "$stage/"
mv source/norito.evidence "$stage/"
if [ -f string-benchmark ]; then cp string-benchmark "$stage/"; fi
if [ -n "$log" ]; then cp string.log "$stage/"; fi
"$driver" receipt "$stage" >"$stage/coverage.json"
mv verification-sources.json "$stage/"
states=$("$driver" states)
sh "$native/proof_store.sh" pack "$stage"
pending=$(mktemp "$out/.coverage.XXXXXXXX")
cp "$stage/coverage.json" "$pending"
mv "$pending" "$out/coverage.json"
pending=
stage=
printf '%s %s\n' "$states" "$out/coverage.json"
"$driver" gate
