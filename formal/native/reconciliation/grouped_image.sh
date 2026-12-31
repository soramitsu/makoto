#!/bin/sh
# usage: grouped_image.sh IMAGE chain|slices NEW_DIR
# Take the grouped batch and its scalar fallback out of one linked program.
# NEW_DIR gets image, code (both bodies with their addresses), batch and
# scalar. The address and the bytes of the batch must be the pinned ones,
# and both frames together must need 1,088 bytes of stack.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
if [ "$#" != 3 ]; then
    echo 'usage: grouped_image.sh IMAGE chain|slices NEW_DIR' >&2
    exit 2
fi
image=$1 kind=$2
case $kind in chain|slices) ;; *) echo 'expected chain or slices' >&2; exit 2 ;; esac
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
mkdir "$3"
out=$(CDPATH='' cd -- "$3" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/ask_checker.sh"
fail() { echo "$1" >&2; exit 1; }
tool() {
    sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/$1" >&2 || return 1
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
paths=${PATH_CONTROLS:-$(tool path_controls)}
reader=${MACHO_IMAGE:-$(compiled image)}
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
stack=${TIMED_CLOSURE:-$(compiled timed_closure)}
"$paths" file "$image" 1048576 >"$out/image" 2>/dev/null || fail 'grouped image'
printf '%s\n' '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","_mk_fn7"]' >"$dir/names"
status=0
ask_checker "$reader" code "$out/image" "$dir/names" >"$dir/selected" 2>/dev/null || status=$?
if [ "$status" != 0 ]; then
    # The reader has one message for every function that it cannot select.
    # Keep that message for an unsupported link and name the symbol otherwise.
    ask_checker "$reader" index "$out/image" >"$dir/index" || exit 1
    [ "$status" = 1 ] || fail 'the image reader failed'
    for name in _makoto_23niue_fee_reconciliation_14reconciliation_record_batch _mk_fn7; do
        echo "[\"$name\"]" >"$dir/names"
        ask_checker "$reader" code "$out/image" "$dir/names" >"$dir/selected" 2>/dev/null ||
            fail "missing or ambiguous symbol $name"
    done
    fail 'different grouped code'
fi
# The file reader prints nothing for an empty file. No code comes from one.
[ -s "$out/image" ] || fail 'invalid Core inputs'
ask_checker "$trials" select "$kind" "$dir/selected" >"$dir/bodies" || fail 'different grouped code'
read -r entry target <"$dir/bodies"
tail -c 7812 "$dir/bodies" >"$out/code"
tail -c 7804 "$out/code" | head -c 1688 >"$out/batch"
tail -c 6108 "$out/code" >"$out/scalar"
ask_checker "$stack" grouped-frame "$out/batch" "$out/scalar" "$entry" "$target" >"$dir/depth"
test "$(cat "$dir/depth")" = 1088 || fail 'different grouped code'
finished=yes
