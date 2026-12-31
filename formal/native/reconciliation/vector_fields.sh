#!/bin/sh
# The two decoders consume the same instruction words. sail_trials gives the
# typed operands and the register increment for LD1R.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: vector_fields.sh --image FILE --kind chain|slices --sail FILE [--mutations]'; }
invalid() { usage >&2; exit 2; }
image='' kind='' sail='' changes=0
while test "$#" -gt 0; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --mutations) changes=1; shift; continue ;;
        --*=*) key=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid
            case $2 in -*) invalid ;; esac
            key=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $key in
        --kind) case $value in chain|slices) kind=$value ;; *) invalid ;; esac; continue ;;
    esac
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in --image) image=$value ;; --sail) sail=$value ;; *) invalid ;; esac
done
test -n "$image" && test -n "$kind" && test -n "$sail" || invalid
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    sh "$here/../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/$1" >&2 || return 1
    echo "$dir/$1"
}
# The self-hosted driver cannot read every package yet. Kamotsu builds the others.
compiled() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$dir/$1"
    cp -R "$src/src" "$src/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2 || return 1
    echo "$dir/$1/target/debug/$1"
}
native=${VECTOR_OPERANDS:-$(tool vector_operands)}
"$native" snapshot "$sail" >"$dir/source"
paths=${PATH_CONTROLS:-$(tool path_controls)}
if ! "$paths" file "$image" 1048576 >"$dir/image-bytes" 2>/dev/null; then
    echo 'grouped image' >&2
    exit 1
fi
reader=${MACHO_IMAGE:-$(compiled image)}
printf '%s\n' '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","_mk_fn7"]' >"$dir/names"
"$reader" code "$dir/image-bytes" "$dir/names" >"$dir/selected"
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
if ! "$trials" select "$kind" "$dir/selected" >"$dir/bodies"; then
    echo 'different grouped code' >&2
    exit 1
fi
read -r entry target <"$dir/bodies"
tail -c 7812 "$dir/bodies" >"$dir/code"
tail -c 7804 "$dir/code" | head -c 1688 >"$dir/batch"
tail -c 6108 "$dir/code" >"$dir/scalar"
stack=${TIMED_CLOSURE:-$(compiled timed_closure)}
"$stack" grouped-frame "$dir/batch" "$dir/scalar" "$entry" "$target" >"$dir/depth"
test "$(cat "$dir/depth")" = 1088
masks=${SAIL_MASKS:-$(tool sail_masks)}
"$native" plan "$dir/code" "$changes" >"$dir/input"
effects=${SAIL_TRIALS:-$(tool sail_trials)}
"$effects" operands "$dir/input" >"$dir/operands"
"$masks" decode "$dir/source" "$dir/operands" >"$dir/clauses"
"$native" audit "$dir/code" "$changes" "$kind" "$dir/image-bytes" "$dir/operands" "$dir/clauses"
finished=yes
