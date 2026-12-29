#!/bin/sh
# The native reader authenticates the input modules, generates the Lean
# invocation list and checks the ordered axiom ledger. The shell launches
# the local Lean executables and retains each process's combined output.
set -efu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() { echo "usage: $0 --corrected DIR --lean-bin DIR --output NEW_DIRECTORY"; }
invalid() { usage >&2; exit 2; }
corrected='' lean='' output=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --corrected|--lean-bin|--output)
            test "$#" -ge 2 || invalid
            option=$1 value=$2
            shift 2 ;;
        --corrected=*|--lean-bin=*|--output=*)
            option=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    case "$option" in
        --corrected) corrected=$value ;;
        --lean-bin) lean=$value ;;
        --output) output=$value ;;
    esac
done
test -n "$corrected" && test -n "$lean" && test -n "$output" || invalid
corrected=$(CDPATH='' cd -- "$corrected" && pwd)
lean=$(CDPATH='' cd -- "$lean" && pwd)
mkdir -p -- "$(dirname "$output")"
mkdir -- "$output"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
if [ -z "${WRAPPER_DEPTH:-}" ]; then
    cp -R "$here/wrapper_depth/src" "$here/wrapper_depth/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    WRAPPER_DEPTH=$tmp/target/debug/wrapper_depth
fi
bin=$(CDPATH='' cd -- "$(dirname "$WRAPPER_DEPTH")" && pwd)/$(basename "$WRAPPER_DEPTH")
CDPATH='' cd -- "$output"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
cp "$here/top_depth.json" "$here/top_depth.sh" .
mkdir wrapper_depth
cp -R "$here/wrapper_depth/src" "$here/wrapper_depth/Kamotsu.toml" wrapper_depth/
"$bin" prepare top_depth.json "$corrected" "$here" >"$tmp/commands"
n=0
while read -r tool args; do
    case "$tool" in lean|leanchecker) ;; *) exit 1 ;; esac
    if [ "$n" = 12 ]; then "$bin" queries top_depth.json >DepthAxioms.lean; fi
    status=0
    # The reader emits fixed space-delimited flags and local module names.
    # shellcheck disable=SC2086
    "$lean/$tool" $args </dev/null >"$tmp/$n" 2>&1 || status=$?
    "$bin" log "$tmp" "$n" "$status" >"$tmp/lean.json"
    mv "$tmp/lean.json" lean.json
    if [ "$status" != 0 ]; then
        head -c 1000 "$tmp/$n" >&2
        exit 1
    fi
    n=$((n+1))
done <"$tmp/commands"
test "$n" = 13
"$bin" report top_depth.json "$tmp/12" >"$tmp/report.json"
rm TopControl.olean TopWrappers.olean TopPaths.olean TopRepair.olean TopCorrected.olean TopDepth.olean
mv "$tmp/report.json" report.json
echo 'All four programs ranked, seven internal levels sufficient. Six fail on haltLater.'
