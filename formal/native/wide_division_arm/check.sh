#!/bin/sh
# Keep compilation and kernel replay in a private tree. The Makoto driver
# checks both linked images, lifts the paths and inspects the proof logs.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
# shellcheck source=../saniwa/readers.sh
. "$here/../saniwa/readers.sh"
usage() { echo "usage: $0 --lean-bin DIR [--mutations]"; }
case ${1-} in -h|--help) usage; exit 0 ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/wide-division-arm.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
driver=${MAKOTO_WIDE_DIVISION_ARM:-$(build_reader wide_division_arm)}
if ! "$driver" options "$@" >"$work/options"; then usage >&2; exit 2; fi
bin=$(jq -er '."lean-bin"' "$work/options")
tools=$(CDPATH='' cd "$bin" && pwd -P)
mutations=$(jq -er 'if .mutations then 1 else 0 end' "$work/options")
reader=${MAKOTO_IMAGE_READER:-$(build_reader image)}
mkdir "$work/job" "$work/job/audit"
cd "$work/job"
export LEAN_PATH="$PWD"
"$tools/lean" --version >version 2>&1
cp "$here"/*.lean.inc .
cp "$root/formal/lean/audit/WideDivision.lean" "$root/formal/lean/audit/WideDivisionArm.lean" audit/
cgen="$root/crates/makoto-cgen"
cp "$cgen/benchmarks/wide_division_current.c" pair.c
check=0
if [ -f "$cgen/src/int128.rs" ]; then cp "$cgen/src/int128.rs" emitter; check=1; fi
"$driver" prepare "$check"
for name in current signed_pair; do
    clang -std=c11 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror -c "$name.c"
    clang -dynamiclib -Wl,-no_fixup_chains "$name.o" -o "$name.dylib"
    printf '["_%s","_mk_w_quotient"]\n' "$name" >request
    "$reader" index "$name.dylib" >"$name.index"
    "$reader" code "$name.dylib" request >"$name.code"
    "$reader" export "$name.dylib" "_$name" >"$name.export"
done
"$driver" generate "$mutations"
export PATH="$tools:$PATH"
compile() {
    "$tools/lean" -j2 -s65536 -DautoImplicit=false -DwarningAsError=true "$@"
}
for path in audit/WideDivision audit/WideDivisionArm Checks; do
    if ! compile -o "$path.olean" "$path.lean" >"$path.log" 2>&1; then
        cat "$path.log" >&2
        exit 1
    fi
    if ! "$tools/leanchecker" "$(printf '%s' "$path" | tr / .)" >checker.log 2>&1; then
        cat checker.log >&2
        exit 1
    fi
done
if [ "$mutations" = 1 ]; then
    for i in 0 1 2 3 4 5; do
        cp "Bad$i.lean" Bad.lean
        rc=0
        compile Bad.lean >"Bad$i.log" 2>&1 || rc=$?
        if [ "$rc" != 1 ]; then
            echo "unexpected Lean exit $rc for mutation $i" >&2
            exit 1
        fi
    done
fi
"$driver" report "$mutations"
