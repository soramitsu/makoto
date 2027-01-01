#!/bin/sh
# Replay the reviewed public String encoder or check only its export guard.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: public_library.sh --image FILE --core CORE --out DIR'
    echo '       [--preflight-only | [--replay-frame DIR] [--jobs N]]'
}
bad() { usage >&2; exit 2; }
image='' core='' out='' jobs=3 archive='' preflight=false
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --preflight-only) preflight=true; shift; continue ;;
    esac
    [ "$#" -gt 1 ] && [ -n "$2" ] || bad
    case $1 in
        --image) image=$2 ;;
        --core) core=$2 ;;
        --out) out=$2 ;;
        --jobs) jobs=$2 ;;
        --replay-frame) archive=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
worker=$here/../encoder_frame.sh
if "$preflight"; then
    [ -z "$archive" ] && [ "$jobs" = 3 ] || bad
    exec sh "$worker" --public-preflight "$image" "$core" "$out"
fi
case $jobs in [1-9]|[12][0-9]|3[012]) ;; *) bad ;; esac
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
[ ! -d "$out/qualification.json" ] || exit 1
tmp=$(mktemp -d "$out/.public-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
work=$tmp/work
stage=$tmp/proofs-${tmp##*-}
mkdir "$work" "$stage"
cp "$image" "$stage/libnorito_string.dylib"
cp "$core" "$stage/library.core.json"
build() {
    name=${1##*/}
    mkdir "$tmp/$name"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    echo "$tmp/$name/target/debug/$name"
}
checker=${MAKOTO_PUBLIC_FRAME:-$(build public_frame)}
if ! "$checker" reviewed "$stage/library.core.json" > "$work/identity"; then
    echo 'expected the reviewed native_string source and dependency Core' >&2
    exit 1
fi
reader=${MAKOTO_IMAGE_READER:-$(build ../image)}
symbol=_makoto_13norito_string_7strings_encode
printf '["%s"]\n' "$symbol" > "$work/symbols"
"$reader" code "$stage/libnorito_string.dylib" "$work/symbols" > "$work/code"
"$reader" export "$stage/libnorito_string.dylib" "$symbol" > "$work/export"
"$checker" request "$stage" "$work" "$jobs" > "$work/request"
set -- "$work" "$stage"
if [ -n "$archive" ]; then set -- "$@" "$archive"; fi
MAKOTO_PUBLIC_FRAME=$checker MAKOTO_IMAGE_READER=$reader sh "$worker" --public-replay "$@"
"$checker" report "$stage" "$work" "$jobs" > "$tmp/qualification.json"
cp "$tmp/qualification.json" "$stage/qualification.json"
sh "$here/../proof_store.sh" pack "$stage"
[ ! -e "$out/${stage##*/}" ] || exit 1
mv "$stage" "$out/"
mv -f "$tmp/qualification.json" "$out/qualification.json"
jq -r '"Verified \(.image_sha256) \(.partitions|length) encoder paths"' "$out/qualification.json"
