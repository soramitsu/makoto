#!/bin/sh
# Replay the first structured trial in the interpreter, including variants
# used by native selection. check.sh separately checks proof replay.
#   cases_check.sh SEED FRONT [TRAIN]
# FRONT is the standalone package front end from toolchain/front.
set -efu
if [ "$#" != 2 ] && [ "$#" != 3 ]; then echo "usage: cases_check.sh SEED FRONT [TRAIN]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
full() { printf '%s/%s\n' "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)" "$(basename "$1")"; }
seed=$(full "$1")
front=$(full "$2")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-structured.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp" XDG_CACHE_HOME="$tmp/cache"
mkdir "$HOME" "$XDG_CACHE_HOME" "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
if [ "$#" = 3 ]; then train=$(full "$3")
else
    train=$tmp/train
    sh "$here/build.sh" "$seed" "$train" "$tmp/tests"
    "$tmp/tests"
fi
cd "$root"
sh toolchain/build-tool.sh "$seed" "$here/rows_test.mkt" "$tmp/verify" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json
sh "$here/packages.sh" "$tmp/fixtures"
hash() {
    if command -v sha256sum > /dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64
}
compile() {
    "$front" emit-core --std "$tmp/std" "$1" > "$2" 2> "$tmp/log" || { cat "$tmp/log" >&2; return 1; }
    test -s "$2"
}
# The final case also checks its report against the preceding learned stop.
for name in hf-two to-totals to-scores to-labels out-at out-nodes vg-nodes lt lg st-seq st-stream st-pred sg-stop fg-func cs-stop; do
    grep "^$name|" "$here/cases/requests.txt" > "$tmp/request"
    IFS='|' read -r key package rank options < "$tmp/request"
    test "$key" = "$name" && test "$rank" = 0 || exit 1
    # The package studies also search other widths. These three unit cases
    # require the explicit two-channel model.
    case "$name" in out-at|out-nodes|vg-nodes) options="$options --hidden-width 2" ;; esac
    module=$(printf '%s\n' "$options" | sed 's/.*--as \([a-z_0-9]*\)::.*/\1/')
    cd "$tmp/fixtures/$package"
    compile "$PWD" "$tmp/old"
    # The recorded options are individual words without blanks.
    # shellcheck disable=SC2086
    set -- $options
    "$train" show "$tmp/old" "$@" > "$tmp/$name.show"
    variant=$(awk '/^== / && ++i==3 { print (NF==1 ? "-" : $2); exit }' "$tmp/$name.show")
    test -n "$variant"
    work=$tmp/new-$name
    mkdir "$work" "$work/src"
    cp Kamotsu.toml "$work/"
    cp "src/$module.spec.mkt" "$work/src/"
    "$train" write "src/$module.mkt" "$work" 0 "$tmp/old" "$@"
    forms=plain
    if [ "$variant" = - ]; then
        test ! -f "$work/second.mkt"
        ! grep -q "^$name second " "$here/cases/recorded.txt" || exit 1
    else
        test -s "$work/second.mkt"
        if cmp -s "$work/plain.mkt" "$work/second.mkt"; then echo "$name: identical variants" >&2; exit 1; fi
        forms='plain second'
    fi
    for form in $forms; do
        mv "$work/$form.mkt" "$work/src/$module.mkt"
        compile "$work" "$tmp/new"
        "$train" check "$tmp/new" 0 "$tmp/old" "$@" > "$tmp/$name.$form"
        awk -v n="$name" -v f="$form" '$1==n && $2==f {print $3, $5}' "$here/cases/recorded.txt" > "$tmp/expected"
        printf '%s %s\n' "$(hash "$work/src/$module.mkt")" "$(cat "$tmp/$name.$form")" > "$tmp/got"
        diff -u "$tmp/expected" "$tmp/got"
    done
    if [ "$name" = lg ]; then
        "$train" wrong "$tmp/old" "$@" > "$tmp/wrong"
        printf '%s\n' 'generated output lengths disagree with the teacher' 'emitted code disagrees with structured predictions' | cmp - "$tmp/wrong"
    fi
    "$tmp/verify" "$name" "$tmp/$name.show" "$tmp/$name.plain" "$variant" "$tmp/$name.second" "$tmp/fg-func.plain"
    echo "$name passed ($forms)"
done
