#!/bin/sh
# Check that incomplete or misbound proofs cannot qualify a release.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: composition_mutations.sh ARCHIVE [--image IMAGE] [--core CORE]'
    echo '       composition_mutations.sh --index-replays MANIFEST --image IMAGE --core CORE'
}
bad() { usage >&2; exit 2; }
archive='' index='' image='' core=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --index-replays|--image|--core)
            [ "$#" -gt 1 ] && [ -n "$2" ] || bad
            case $1 in
                --index-replays) index=$2 ;;
                --image) image=$2 ;;
                --core) core=$2 ;;
            esac
            shift 2 ;;
        -*) bad ;;
        *) [ -z "$archive" ] || bad; archive=$1; shift ;;
    esac
done
if [ -n "$archive" ]; then
    archive=$(CDPATH='' cd "$archive" && pwd -P)
    [ -n "$image" ] || image=$archive/build/library.dylib
    [ -n "$core" ] || core=$archive/build/library.core.json
else
    [ -n "$index" ] && [ -n "$image" ] && [ -n "$core" ] || bad
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/composition.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
stage=$tmp/jobs
mkdir "$stage"
if [ -n "${MAKOTO_COMPOSITION_CONTROLS:-}" ]; then
    check=$MAKOTO_COMPOSITION_CONTROLS
else
    cp -R "$here/composition_controls/Kamotsu.toml" "$here/composition_controls/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    check=$tmp/target/debug/composition_controls
fi
sources=$here/composition_controls/sources.json
cp "$image" "$tmp/image"
cp "$core" "$tmp/core"
if [ -n "$index" ]; then
    root=$(CDPATH='' cd "$(dirname "$index")" && pwd -P)
    "$check" index "$stage" "$root" "$sources" "$tmp/core" "$index"
else
    "$check" archive "$stage" "$archive" "$sources" "$tmp/core"
fi
"${PYTHON:-python3}" -IB "$here/composition.py" --control-observations "$tmp/image" "$tmp/core" "$stage"
cmp "$tmp/image" "$image"
cmp "$tmp/core" "$core"
"$check" finish "$stage"
