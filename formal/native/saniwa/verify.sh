#!/bin/sh
# Replay a frozen source snapshot before producing or checking A2 objects.
set -eu
umask 077
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
usage() {
    cat <<'EOF'
usage: sh verify.sh {produce|replay} --image FILE --core FILE --ofuda FILE --evidence FILE
       [--package DIR] [--kamotsu FILE] [--policy FILE --reviews DIR]
       [--guards|--widths|--loops|--padding|--tails|--spans|--crc-step]
       sh verify.sh --span-replay PUBLIC WRITER EVIDENCE OUT
       sh verify.sh --span-transfer-replay PUBLIC OFUDA ARTIFACT OUT --package DIR --kamotsu FILE
          [--evidence FILE] [--policy FILE --reviews DIR]
       sh verify.sh --scalar-controls --image FILE --core FILE --ofuda FILE --evidence FILE
       sh verify.sh --emit FAMILY IMAGE CORE
       sh verify.sh --controls FAMILY IMAGE CORE OUT [--receipt FILE]
EOF
}
bad() { usage >&2; exit 2; }
operation=${1:-}
case "$operation" in
    produce|replay) shift ;;
    --observe-span-effects|--span-replay|--span-transfer-replay) exec bash "$here/span_checks/replay.sh" "$@" ;;
    --scalar-controls) shift; exec bash "$here/scalar_checks/check.sh" "$@" ;;
    --controls) shift; exec bash "$here/counterexamples/check.sh" "$@" ;;
    --emit) shift; exec bash "$here/goals.sh" "$@" ;;
    --help|-h) usage; exit ;;
    *) bad ;;
esac
absolute() {
    case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s/%s\n' "$PWD" "$1" ;; esac
}
family=scalar
package=$root/libraries/norito
verifier=${KAMOTSU:-kamotsu}
policy='' reviews='' image='' core='' ofuda='' evidence=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit ;;
        --guards|--widths|--loops|--padding|--tails|--spans|--crc-step)
            [ "$family" = scalar ] || bad
            family=${1#--}
            shift
            continue ;;
    esac
    case "$1" in
        --*=*) pair=$1; shift; set -- "${pair%%=*}" "${pair#*=}" "$@" ;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || bad
    case "$2" in --*) bad ;; esac
    path=$(absolute "$2")
    case "$1" in
        --package) package=$path ;;
        --kamotsu) verifier=$path ;;
        --image) image=$path ;;
        --core) core=$path ;;
        --ofuda) ofuda=$path ;;
        --evidence) evidence=$path ;;
        --policy) policy=$path ;;
        --reviews) reviews=$path ;;
        *) bad ;;
    esac
    shift 2
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$ofuda" ] && [ -n "$evidence" ] || bad
if [ -n "$policy$reviews" ]; then
    [ -n "$policy" ] && [ -n "$reviews" ] || bad
    set -- --policy "$policy" --reviews "$reviews"
fi

case $verifier in */*) verifier=$(realpath "$verifier") ;; esac

tmp=$(mktemp -d)
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
output=''
cleanup() {
    if [ -n "$output" ]; then rm -f "$output"; fi
    rm -rf "$tmp"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${MAKOTO_EVIDENCE_BUNDLE:-}" ]; then
    cp -R "$here/evidence_bundle/Kamotsu.toml" "$here/evidence_bundle/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    MAKOTO_EVIDENCE_BUNDLE=$tmp/target/debug/evidence_bundle
fi
export MAKOTO_EVIDENCE_BUNDLE
cert=$tmp/norito.ofuda
canonical=$tmp/norito.core
cp "$ofuda" "$cert"
case "${ofuda##*/}" in
    *.*) objects=${ofuda%.*}.evidence ;;
    *) objects=$ofuda.evidence ;;
esac
cp -RH "$objects" "$tmp/norito.evidence"
cp "$image" "$tmp/library.dylib"
"$MAKOTO_EVIDENCE_BUNDLE" source "$core" "$cert" >"$canonical" || {
    echo 'requires the matching proved, capability-free Norito source certificate' >&2
    exit 1
}
(cd "$root" && KAMOTSU_JOBS=${KAMOTSU_JOBS:-10} "$verifier" --package "$package" verify "$cert" "$canonical" "$@")
set -- "$family" "$tmp/library.dylib" "$canonical" "$cert" "$tmp/native"
if [ "$operation" = replay ]; then set -- "$@" "$evidence"; fi
sh "$here/native_evidence.sh" "$@" >"$tmp/summary"
"$MAKOTO_EVIDENCE_BUNDLE" message "$tmp/summary" >"$tmp/message"
if [ "$operation" = produce ]; then
    dir=$(dirname "$evidence")
    mkdir -p "$dir"
    [ ! -d "$evidence" ] || exit 1
    output=$(mktemp "$dir/.native-a2.XXXXXXXX")
    cat "$tmp/native/native.a2.json" >"$output"
    mv -f "$output" "$evidence"
    output=''
fi
cat "$tmp/message"
