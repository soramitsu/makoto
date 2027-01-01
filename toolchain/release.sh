#!/bin/sh
# Host orchestration only. The source checker verifies the proofs against
# the same in-memory snapshot used for code generation. Never run a supplied
# artifact during verification. These bundles are local and unsigned.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
bin=${BIN:-$here/../target/toolchain}
usage() {
    echo 'usage: sh toolchain/release.sh (build|verify) PACKAGE SOURCE_LOCK BUNDLE' >&2
    exit 2
}
[ "$#" -eq 4 ] || usage
pkg=$2
pin=$3
bundle=$4
case "$1" in
    build)
        if [ -e "$bundle" ] || [ -L "$bundle" ]; then
            echo "Output already exists at $bundle" >&2
            exit 1
        fi
        work=$(mktemp -d "$bundle.build.XXXXXXXX")
        ;;
    verify)
        work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-check.XXXXXXXX")
        ;;
    *) usage ;;
esac
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$1" = build ]; then
    "$bin/makoto-source" prove "$pkg" "$pin" > "$work/source.proof"
    proof=$work/source.proof
else
    proof=$bundle/source.proof
    [ -f "$bundle/program" ] && [ ! -L "$bundle/program" ] || exit 1
fi
"$bin/makoto-source" verify "$pkg" "$pin" "$proof"
"$bin/makoto-source" emit "$pkg" "$pin" "$proof" > "$work/program.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/program.c" -o "$work/program"
if [ "$1" = build ]; then
    rm "$work/program.c"
    mv "$work" "$bundle"
    trap - EXIT
    echo "Built unsigned makoto-seed-affine/7-word/15-local/1 bundle at $bundle"
else
    cmp "$work/program" "$bundle/program"
    echo 'Rebuilt executable matches the supplied program.'
fi
