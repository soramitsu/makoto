#!/bin/sh
# Only Lean runs in the disposable job. The linked image is never executed.
set -eu
usage() {
    echo 'usage: linked_controls.sh --image FILE --proof DIR --lean-bin DIR' >&2
    exit 2
}
image='' proof='' lean_bin=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) echo 'usage: linked_controls.sh --image FILE --proof DIR --lean-bin DIR'; exit 0 ;;
        --image|--proof|--lean-bin)
            [ "$#" -ge 2 ] || usage
            key=$1; value=$2; shift 2 ;;
        --image=*|--proof=*|--lean-bin=*) key=${1%%=*}; value=${1#*=}; shift ;;
        *) usage ;;
    esac
    case "$key" in
        --image) image=$value ;;
        --proof) proof=$value ;;
        --lean-bin) lean_bin=$value ;;
    esac
done
[ -n "$image" ] && [ -n "$proof" ] && [ -n "$lean_bin" ] || usage
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
proof=$(CDPATH='' cd -- "$proof" && pwd)
lean_bin=$(CDPATH='' cd -- "$lean_bin" && pwd)
[ -x "$lean_bin/lean" ] || usage
limit=$(command -v timeout || command -v gtimeout) || {
    echo 'linked_controls needs timeout or gtimeout' >&2; exit 1
}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/linked-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
build() {
    mkdir "$tmp/$2"
    cp -R "$1/Kamotsu.toml" "$1/src" "$tmp/$2/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$2" build >&2
}
reader=${MAKOTO_IMAGE_READER:-}
if [ -z "$reader" ]; then
    build "$here/../image" image
    reader=$tmp/image/target/debug/image
fi
projection=${MAKOTO_PROJECTION:-}
if [ -z "$projection" ]; then
    build "$here/projection" projection
    projection=$tmp/projection/target/debug/projection
fi
printf '%s\n' '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' > "$tmp/request"
"$reader" code "$image" "$tmp/request" > "$tmp/code"
mkdir "$tmp/job"
controls() {
    "$projection" "$1" "$tmp/code" "$here/projection/changes.json" \
        "$here/projection/catalog.json" "$here" "$proof" "$tmp/job"
}
controls control-plan > "$tmp/names"
while IFS= read -r name; do
    status=0
    (cd "$tmp/job" && LEAN_PATH="$proof" "$limit" 600 \
        "$lean_bin/lean" -s65536 -j1 "$tmp/job/$name.lean") \
        </dev/null > "$tmp/job/$name.log" 2>&1 || status=$?
    printf '%s' "$status" > "$tmp/job/$name.status"
    [ "$status" = 1 ] || break
done < "$tmp/names"
controls control-report
