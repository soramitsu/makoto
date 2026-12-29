#!/bin/sh
# Check the linked copy dependency, then all width/capacity classes.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: length_write.sh ARTIFACT CORE --output DIR [--benchmark EXE]'
}
bad() { usage >&2; exit 2; }
image='' core='' out='' bench=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --output) [ "$#" -ge 2 ] || bad; shift; out=$1 ;;
        --output=*) out=${1#*=} ;;
        --benchmark) [ "$#" -ge 2 ] || bad; shift; bench=$1 ;;
        --benchmark=*) bench=${1#*=} ;;
        -*) bad ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           else bad
           fi ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
tmp=$(mktemp -d "${TMPDIR:-/tmp}/length-write.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cp -- "$image" "$tmp/library"
cp -- "$core" "$tmp/core"
if [ -n "$bench" ]; then cp -- "$bench" "$tmp/program"; fi
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
build() {
    name=${1##*/}
    mkdir "$tmp/$name"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    echo "$tmp/$name/target/debug/$name"
}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
tables=${MAKOTO_CORE_TABLES:-$(build core_tables)}
writer=${MAKOTO_LENGTH_WRITE:-$(build length_write)}
fields=${MAKOTO_FIELD_TRACE:-$(build release/field_trace)}
MAKOTO_IMAGE_READER=$reader sh "$here/text_copy.sh" --image "$tmp/library" --core "$tmp/core" > "$tmp/copy"
"$reader" ranges "$tmp/library" "$tmp/core" > "$tmp/ranges"
"$tables" select "$tmp/core" "$here/length_write/core.json" "$tmp/ranges" "$tmp/library" > "$tmp/selected"
"$fields" widths > "$tmp/widths"
set -- "$tmp/selected" "$tmp/widths" "$here/LengthWrite.lean.inc"
if [ -n "$bench" ]; then
    "$reader" index "$tmp/program" > "$tmp/index"
    "$writer" timed "$@" "$tmp/index" "$tmp/program" > "$tmp/result"
else
    "$writer" linked "$@" > "$tmp/result"
fi
src=$out/LengthWriteCandidate.lean
tail -n +2 "$tmp/result" > "$src"
cd "$here/../lean"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
lake env lean -DwarningAsError=true -R "$out" -o "$out/LengthWriteCandidate.olean" "$src"
lake env leanchecker LengthWriteCandidate
head -n 1 "$tmp/result" | tr '"' "'"
