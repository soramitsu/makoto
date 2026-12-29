#!/bin/sh
# Compare each proposed edit with the independent checker for that entry.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() { echo 'usage: sha_mutations.sh [--release] IMAGE CORE'; }
mode=sha-checked
case ${1-} in
    -h|--help) usage; exit 0 ;;
    --release) mode=sha-release; shift ;;
esac
if [ "$#" = 3 ] && [ "$3" = --release ]; then
    mode=sha-release
    set -- "$1" "$2"
fi
[ "$#" = 2 ] || { usage >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/sha-mutations.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cp -- "$1" "$tmp/program"
cp -- "$2" "$tmp/core"
build() {
    mkdir "$tmp/$1"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build image)}
controls=${MAKOTO_IMAGE_CONTROLS:-$(build image_controls)}
if [ "$mode" = sha-release ]; then
    buffers=${MAKOTO_CHECKED_BUFFERS:-$(build checked_buffers)}
    "$MAKOTO_IMAGE_READER" ranges "$tmp/program" "$tmp/core" >"$tmp/ranges"
    "$buffers" metadata "$tmp/core" "$tmp/ranges" >"$tmp/table"
    count=7
else
    "$MAKOTO_IMAGE_READER" index "$tmp/program" >"$tmp/table"
    count=9
fi
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(build core_tables)}
MAKOTO_COMPRESSION=${MAKOTO_COMPRESSION:-$(build compression)}
MAKOTO_INITIAL_EFFECTS=${MAKOTO_INITIAL_EFFECTS:-$(build initial_effects)}
MAKOTO_UPDATE_EFFECTS=${MAKOTO_UPDATE_EFFECTS:-$(build update_effects)}
MAKOTO_SHA_WRAPPERS=${MAKOTO_SHA_WRAPPERS:-$(build sha_wrappers)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_COMPRESSION
export MAKOTO_INITIAL_EFFECTS MAKOTO_UPDATE_EFFECTS MAKOTO_SHA_WRAPPERS
check() {
    case "$worker" in
        initial) sh "$here/initial_effects/check.sh" "$1" "$tmp/core" "$tmp/proof" ;;
        compression) sh "$here/compression/check.sh" "$1" "$tmp/core" "$tmp/proof" ;;
        update) sh "$here/update_effects/check.sh" "$1" "$tmp/core" "$tmp/proof" ;;
        final) sh "$here/sha_wrappers/check.sh" "$1" "$tmp/core" "$tmp/proof" ;;
        digest) sh "$here/sha_wrappers/check.sh" --digest "$1" "$tmp/core" "$tmp/proof" ;;
        tests) sh "$here/sha_wrappers/check.sh" --tests "$1" "$tmp/core" "$tmp/available" "$tmp/proof" ;;
        *) echo 'unknown SHA proof worker' >&2; return 2 ;;
    esac
}
i=0
while [ "$i" -lt "$count" ]; do
    "$controls" "$mode" "$tmp/table" "$tmp/program" "$i" >"$tmp/packet"
    head -n 4 "$tmp/packet" >"$tmp/dispatch"
    worker=$(sed -n '1p' "$tmp/dispatch")
    label=$(sed -n '2p' "$tmp/dispatch")
    reason=$(sed -n '3p' "$tmp/dispatch")
    sed -n '4p' "$tmp/dispatch" >"$tmp/available"
    tail -n +5 "$tmp/packet" >"$tmp/candidate"
    if cmp -s "$tmp/candidate" "$tmp/program"; then echo "ineffective edit $i" >&2; exit 1; fi
    # The legacy table has no expected words. Require a successful
    # original replay before crediting any negative result for a worker.
    if [ "$mode" = sha-checked ] && [ ! -s "$tmp/$worker.ok" ]; then
        check "$tmp/program" >"$tmp/$worker.ok"
        test -s "$tmp/$worker.ok"
    fi
    rc=0
    check "$tmp/candidate" >"$tmp/output" 2>"$tmp/error" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/output" ] || [ ! -s "$tmp/error" ]; then
        cat "$tmp/error" >&2
        echo "expected refusal for $label" >&2
        exit 1
    fi
    if [ "$mode" = sha-release ]; then
        message=$(head -n 1 "$tmp/error")
        case "$message" in
            *"$reason"*) printf 'Rejected %s: %s\n' "$label" "$message" ;;
            *) echo "unexpected rejection for $label ($message)" >&2; exit 1 ;;
        esac
    else
        printf 'Rejected %s\n' "$label"
    fi
    i=$((i+1))
done
