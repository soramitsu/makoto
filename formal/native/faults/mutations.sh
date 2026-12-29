#!/bin/sh
# Generate changes in private copies of the checked image. Only the local
# verifier and its proof dependencies run. The library is input data.
set -eu
usage() {
    echo 'usage: mutations.sh --image FILE --core FILE --ofuda FILE [--source-guards-only] [--case NAME]...'
}
bad() { usage >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/diagnostic-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
image='' core='' cert='' mode=all
: > "$tmp/selected"
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --source-guards-only) mode=guards; shift; continue ;;
        --image|--core|--ofuda|--case)
            [ "$#" -ge 2 ] || bad
            key=$1; value=$2; shift 2 ;;
        --image=*|--core=*|--ofuda=*|--case=*) key=${1%%=*}; value=${1#*=}; shift ;;
        *) bad ;;
    esac
    [ -n "$value" ] || bad
    case "$key" in
        --image) image=$value ;;
        --core) core=$value ;;
        --ofuda) cert=$value ;;
        --case)
            case "$value" in *[!a-zA-Z0-9-]*) bad ;; esac
            printf '%s\n' "$value" >> "$tmp/selected" ;;
    esac
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$cert" ] || bad
build() {
    mkdir "$tmp/$1"
    cp -R "$here/../$1/Kamotsu.toml" "$here/../$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    printf '%s\n' "$tmp/$1/target/debug/$1"
}
cp -- "$image" "$tmp/image.bin"
cp -- "$core" "$tmp/core"
cp -- "$cert" "$tmp/ofuda"
reader=${MAKOTO_IMAGE_READER:-$(build image)}
tool=${MAKOTO_FAULT_MUTATIONS:-$(build fault_mutations)}
"$reader" index "$tmp/image.bin" > "$tmp/layout"
"$reader" ranges "$tmp/image.bin" "$tmp/core" > "$tmp/ranges"
mkdir "$tmp/edits"
"$tool" "$mode" "$tmp/image.bin" "$tmp/core" "$tmp/layout" "$tmp/ranges" \
    "$here/../fault_mutations/cases.json" "$tmp/selected" "$tmp/edits" > "$tmp/names"
# Reuse each checker across cases. Every invocation still decodes the
# changed image afresh and receives a separate output directory.
MAKOTO_IMAGE_READER=$reader
MAKOTO_FAULT_BLOCKS=${MAKOTO_FAULT_BLOCKS:-$(build fault_blocks)}
MAKOTO_FAULT_GUARDS=${MAKOTO_FAULT_GUARDS:-$(build fault_guards)}
MAKOTO_LENGTH_READ=${MAKOTO_LENGTH_READ:-$(build length_read)}
MAKOTO_DIAGNOSTICS=${MAKOTO_DIAGNOSTICS:-$(build diagnostics)}
export MAKOTO_IMAGE_READER MAKOTO_FAULT_BLOCKS MAKOTO_FAULT_GUARDS MAKOTO_LENGTH_READ MAKOTO_DIAGNOSTICS
while IFS= read -r name; do
    status=0
    sh "$here/verify.sh" --image "$tmp/edits/$name.dylib" \
        --core "$tmp/core" --ofuda "$tmp/ofuda" --out "$tmp/$name" \
        </dev/null > "$tmp/stdout" 2> "$tmp/stderr" || status=$?
    saved=0
    if [ -e "$tmp/$name/diagnostics.json" ]; then saved=1; fi
    if ! "$tool" verdict "$name" "$tmp/edits/$name.expected" "$tmp/stdout" "$tmp/stderr" "$status" "$saved"; then
        echo "unexpected verdict for $name" >&2
        tail -c 500 "$tmp/stdout" >&2
        tail -c 500 "$tmp/stderr" >&2
        exit 1
    fi
done < "$tmp/names"
