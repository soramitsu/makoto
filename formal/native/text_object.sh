#!/bin/sh
# Check the linked UTF-8 and slice dependencies before the object proof.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: text_object.sh ARTIFACT CORE [--output DIR] [--release]'
}
bad() { usage >&2; exit 2; }
image='' core='' out='' mode=linked
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --output) [ "$#" -ge 2 ] || bad; shift; out=$1 ;;
        --output=*) out=${1#*=} ;;
        --release) mode=optimized ;;
        -*) bad ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           else bad
           fi ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] || bad
tmp=$(mktemp -d "${TMPDIR:-/tmp}/text-object.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cp -- "$image" "$tmp/library"
cp -- "$core" "$tmp/core"
if [ -z "$out" ]; then out=$tmp/output; fi
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
set -- "$tmp/library" "$tmp/core"
if [ "$mode" = optimized ]; then set -- "$@" --release; fi
build() {
    mkdir "$tmp/$1"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
tables=${MAKOTO_CORE_TABLES:-$(build core_tables)}
MAKOTO_IMAGE_READER=$reader MAKOTO_CORE_TABLES=$tables sh "$here/utf8.sh" "$@" > "$tmp/utf8"
object=${MAKOTO_TEXT_OBJECT:-$(build text_object)}
MAKOTO_IMAGE_READER=$reader sh "$here/text_copy.sh" --image "$tmp/library" --core "$tmp/core" > "$tmp/copy"
"$reader" ranges "$tmp/library" "$tmp/core" > "$tmp/ranges"
"$reader" index "$tmp/library" > "$tmp/index"
"$reader" linkage "$tmp/library" > "$tmp/linkage"
"$tables" select "$tmp/core" "$here/text_object/core.json" "$tmp/ranges" "$tmp/library" > "$tmp/selected"
"$object" bindings "$tmp/index" "$tmp/library" > "$tmp/bindings"
"$object" "$mode" "$tmp/selected" "$tmp/linkage" "$tmp/bindings" "$here/TextObject.lean.inc" > "$tmp/result"
tail -n +2 "$tmp/result" > "$out/TextObjectCandidate.lean"
cd "$here/../lean"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for module in TextCopy TextObject TextObjectCandidate; do
    dir=$here
    if [ "$module" = TextObjectCandidate ]; then dir=$out; fi
    lake env lean -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean"
done
lake env leanchecker TextObjectCandidate
head -n 1 "$tmp/result" | tr '"' "'"
