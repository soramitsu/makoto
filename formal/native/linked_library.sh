#!/bin/sh
# Build the linked Darwin library while retaining each concrete Core entry.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
usage() {
    echo 'usage: linked_library.sh --out DIR [--package DIR] [--compiler MAKOTOC]'
    echo '       [--ofuda FILE] [--artifact FILE] [--release] [--image CANDIDATE]'
}
bad() { usage >&2; exit 2; }
package=$root/libraries/norito
compiler=${MAKOTOC:-makotoc}
out='' cert='' core='' presented='' release=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --release) release=true; shift; continue ;;
    esac
    [ "$#" -gt 1 ] && [ -n "$2" ] || bad
    case $1 in
        --out) out=$2 ;;
        --package) package=$2 ;;
        --compiler) compiler=$2 ;;
        --ofuda) cert=$2 ;;
        --artifact) core=$2 ;;
        --image) presented=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[ -n "$out" ] || bad
compiler=$(command -v "$compiler") || { echo 'missing makotoc, see --compiler' >&2; exit 1; }
[ -n "$cert" ] || cert=$package/target/release/norito.ofuda
[ -n "$core" ] || core=$package/target/release/norito
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
tmp=$(mktemp -d "$out/.link.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$tmp/$1"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
tool=${MAKOTO_LINKED_LIBRARY:-$(build linked_library)}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
cp -- "$core" "$tmp/core"
cp -- "$cert" "$tmp/ofuda"
cp "$here/linked_library/flags.txt" "$tmp/flags"
"$compiler" emit-core "$package" > "$tmp/library.core.json"
"$tool" table "$tmp/ofuda" "$tmp/core" "$tmp/library.core.json" > "$tmp/all.c"
"$compiler" --message-format json obligations "$package" > "$tmp/records"
"$tool" obligations "$tmp/ofuda" "$tmp/records" > "$tmp/statements"
if [ -n "$release" ]; then set -- --release; else set --; fi
"$compiler" emit-c "$@" "$package" > "$tmp/library.c"
(cd "$tmp" && sh "$here/linked_library/link.sh" all.c library.dylib flags "$tmp")
if [ -n "$presented" ]; then
    cmp "$presented" "$tmp/library.dylib" || {
        echo 'release image differs from reproduced candidate' >&2
        exit 1
    }
fi
"$reader" index "$tmp/library.dylib" > "$tmp/index"
"$reader" entries "$tmp/library.dylib" "$tmp/core" > "$tmp/entries"
"$tool" report "$tmp/ofuda" "$tmp/core" "$tmp/library.core.json" "$tmp/records" "$compiler" \
    "$tmp/library.c" "$tmp/library.dylib" "$tmp/index" "$tmp/entries" "$tmp/flags" "$tmp/build.json" > "$tmp/report"
for name in library.core.json library.c all.c library.dylib build.json; do
    mv "$tmp/$name" "$out/$name"
done
cat "$tmp/report"
