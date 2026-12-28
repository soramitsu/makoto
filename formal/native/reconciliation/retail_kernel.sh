#!/bin/sh
# Run Lean and leanchecker only on sources authenticated by kernel_bundle.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --bundle FILE --lean-bin DIR [--jobs 1..5] [--retail DIR --transient DIR --gmp DIR]"
}
invalid() { usage >&2; exit 2; }
tools='' file='' retail='' transient='' gmp='' jobs=1
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --bundle|--lean-bin|--jobs|--retail|--transient|--gmp)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --bundle=*|--lean-bin=*|--jobs=*|--retail=*|--transient=*|--gmp=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    case "$opt" in
        --bundle) file=$value ;;
        --lean-bin) tools=$value ;;
        --jobs) jobs=$value ;;
        --retail) retail=$value ;;
        --transient) transient=$value ;;
        --gmp) gmp=$value ;;
    esac
done
case "$jobs" in [1-5]) ;; *) invalid ;; esac
test -n "$file" && test -n "$tools" || invalid
if [ -n "$retail$transient$gmp" ]; then
    if [ -z "$retail" ] || [ -z "$transient" ] || [ -z "$gmp" ]; then
        echo 'export requires --retail, --transient and --gmp' >&2
        invalid
    fi
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
reader=${KERNEL_BUNDLE:-}
if [ -z "$reader" ]; then
    cp -R "$here/kernel_bundle/src" "$here/kernel_bundle/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/kernel_bundle
fi
mkdir "$work/retail" "$work/transient" "$work/gmp"
if [ -n "$retail" ]; then
    "$reader" export "$work" "$retail" "$transient" "$gmp" >/dev/null
else
    "$reader" stage "$work" "$file" >/dev/null
fi
tools=$(CDPATH='' cd -- "$tools" && pwd -P)
version=$("$tools/lean" --version)
case "$version" in
    'Lean (version 4.30.0,'*) ;;
    *) echo 'requires Lean 4.30.0' >&2; exit 1 ;;
esac
for suite in retail transient gmp; do
    (cd "$work/$suite" && sh "$here/kernel_bundle/replay.sh" "$tools" "$jobs" 65536) > "$work/completed"
    count=$(wc -l <"$work/completed")
    test "$count" -eq "$(wc -l <"$work/$suite/plan")"
    printf 'Replayed %d %s modules.\n' "$count" "$suite"
done
if [ -n "$retail" ]; then
    "$reader" publish "$work" "$file"
else
    "$reader" verify "$work"
fi
