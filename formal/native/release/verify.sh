#!/bin/sh
# Regenerate all source and native checks before publishing one release.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
native=$(CDPATH='' cd "$here/.." && pwd)
root=$(CDPATH='' cd "$native/../.." && pwd)
usage() {
    cat <<'HELP'
usage: verify.sh --out DIR [--package DIR] [--compiler MAKOTOC] [--kamotsu KAMOTSU]
       [--ofuda FILE] [--artifact FILE] [--image FILE] [--require-entries]
       [--policy FILE --reviews DIR] [--replay-call-graph FILE]
       [--replay-effects FILE] [--replay-scalar FILE] [--replay-encoder FILE]
       [--replay-native-a2 FILE] [--replay-guard-a2 FILE] [--replay-widths-a2 FILE]
       [--replay-loops-a2 FILE] [--replay-padding-a2 FILE] [--replay-tails-a2 FILE]
       [--replay-spans-a2 FILE]
HELP
}
bad() { usage >&2; exit 2; }
compiler=${MAKOTOC:-makotoc}
verifier=${KAMOTSU:-kamotsu}
package=$root/libraries/norito
out='' candidate='' ofuda='' artifact='' coverage=partial policy='' reviews=''
effects='' scalar='' encoder='' graph=''
entries='' guards='' widths='' loops='' padding='' tails='' spans=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --require-entries) coverage=complete; shift; continue ;;
        --*=*) pair=$1; shift; set -- "${pair%%=*}" "${pair#*=}" "$@" ;;
    esac
    [ "$#" -ge 2 ] || bad
    case $2 in
        ''|--*) bad ;;
        /*) path=$2 ;;
        *) path=$PWD/$2 ;;
    esac
    case $1 in
        --out) out=$path ;;
        --compiler) compiler=$path ;;
        --kamotsu) verifier=$path ;;
        --package) package=$path ;;
        --image) candidate=$path ;;
        --ofuda) ofuda=$path ;;
        --artifact) artifact=$path ;;
        --policy) policy=$path ;;
        --reviews) reviews=$path ;;
        --replay-effects) effects=$path ;;
        --replay-call-graph) graph=$path ;;
        --replay-scalar) scalar=$path ;;
        --replay-encoder) encoder=$path ;;
        --replay-native-a2) entries=$path ;;
        --replay-guard-a2) guards=$path ;;
        --replay-widths-a2) widths=$path ;;
        --replay-loops-a2) loops=$path ;;
        --replay-padding-a2) padding=$path ;;
        --replay-tails-a2) tails=$path ;;
        --replay-spans-a2) spans=$path ;;
        *) bad ;;
    esac
    shift 2
done
[ -n "$out" ] || bad
if [ -n "$policy$reviews" ] && { [ -z "$policy" ] || [ -z "$reviews" ]; }; then
    echo 'supply --policy and --reviews together' >&2
    exit 2
fi
[ -n "$ofuda" ] || ofuda=$package/target/release/norito.ofuda
[ -n "$artifact" ] || artifact=$package/target/release/norito
case $verifier in */*) verifier=$(realpath "$verifier") ;; esac
mkdir -p "$out"
tmp=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
stage=$tmp/proofs
archive=proofs-${tmp##*-}
[ ! -e "$out/$archive" ] || exit 1
mkdir "$stage" "$stage/source"
cert=$stage/source/norito.ofuda
core=$stage/source/norito.core
image=$stage/build/library.dylib
cp "$ofuda" "$cert"
cp "$artifact" "$core"
cp -RP "${ofuda%.*}.evidence/." "$stage/source/norito.evidence"
if [ -n "$effects" ]; then
    test -s "$effects"
    cp "$effects" "$tmp/previous"
else
    : > "$tmp/previous"
fi
build() {
    name=${1##*/}
    mkdir "$tmp/$name"
    cp -R "$native/$1/Kamotsu.toml" "$native/$1/src" "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    echo "$tmp/$name/target/debug/$name"
}
sources=${MAKOTO_PROOF_SOURCES:-$(build proof_sources)}
"$sources" release "$root" > "$tmp/before"
jq -aS . "$tmp/before" > "$stage/verification-sources.json"
check=${MAKOTO_QUALIFICATION:-$(build release/qualification)}
set -- --out "$stage/build" --compiler "$compiler" --package "$package" --ofuda "$cert" --artifact "$core" --release
if [ -n "$candidate" ]; then set -- "$@" --image "$candidate"; fi
sh "$native/linked_library.sh" "$@" > /dev/null
"$check" prepare "$tmp" > "$tmp/build.json"
mv "$tmp/build.json" "$stage/build/build.json"
set --
if [ -n "$policy" ]; then set -- --policy "$policy" --reviews "$reviews"; fi
if ! (cd "$root" && KAMOTSU_JOBS=${KAMOTSU_JOBS:-10} "$verifier" --package "$package" verify "$cert" "$core" "$@") \
        > "$stage/source-replay.log" 2>&1; then
    tail -c 4000 "$stage/source-replay.log" >&2
    exit 1
fi

# The verifier above admitted this exact capability-free snapshot. Keep
# the A2 writer and both independent instruction observers on these bytes.
MAKOTO_EVIDENCE_BUNDLE=${MAKOTO_EVIDENCE_BUNDLE:-$(build saniwa/evidence_bundle)}
export MAKOTO_EVIDENCE_BUNDLE
portable() {
    family=$1
    folder=$stage/saniwa-$family
    if [ "$family" = scalar ]; then folder=$stage/saniwa; fi
    previous=$2
    set -- "$family" "$image" "$core" "$cert" "$folder"
    if [ -n "$previous" ]; then set -- "$@" "$previous"; fi
    sh "$native/saniwa/native_evidence.sh" "$@" > "$tmp/$family.json"
}
bundles() {
    portable scalar "$entries"
    portable guards "$guards"
    portable widths "$widths"
    portable loops "$loops"
    portable padding "$padding"
    portable tails "$tails"
    portable spans "$spans"
}
call_graph() {
    set -- "$image" "$stage/call-graph"
    if [ -n "$graph" ]; then set -- "$@" --replay "$graph"; fi
    sh "$here/call_graph.sh" "$@" > /dev/null
}
call_graph &
graph_job=$!
sh "$native/flow.sh" --image "$image" --output "$tmp/flow" --build "$stage/flow" &
flow_job=$!
bundles &
a2_job=$!
failed=0
for job in "$graph_job" "$flow_job" "$a2_job"; do
    wait "$job" || failed=1
done
[ "$failed" = 0 ] || exit 1
jq -aS . "$tmp/flow" > "$stage/flow.json"
"$check" groups "$tmp" > "$tmp/portable.json"

sh "$native/crc64_contract.sh" --package "$package" --retain-definitions "$stage/PackageDefs.lean" > "$tmp/contract.json"
(cd "$root" && sh formal/lean/audit/check_norito_crc16.sh --package "$package")
set -- --release-observers "$tmp"
if [ -n "$effects" ]; then set -- "$@" --replay "$effects"; fi
if [ -n "$scalar" ]; then set -- "$@" --replay-scalar "$scalar"; fi
if [ -n "$encoder" ]; then set -- "$@" --replay-encoder "$encoder"; fi
sh "$here/normal_effects.sh" "$@"
if [ -n "$effects" ]; then cmp "$tmp/previous" "$effects"; fi
"$sources" release "$root" > "$tmp/after.json"
"$check" groups "$tmp" > "$tmp/portable.after"
cmp "$tmp/portable.json" "$tmp/portable.after"
"$check" report "$tmp" "$archive" "$coverage" > "$stage/release.json"
count=$(jq -er '.normal_return_entries | length' "$stage/release.json")
cp "$stage/release.json" "$tmp/success"
sh "$native/proof_store.sh" pack "$stage"
mv "$stage" "$out/$archive"
mv "$tmp/success" "$out/release.json"
echo "Accepted release normal-return proofs for $count Core entries"
