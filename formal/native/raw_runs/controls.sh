#!/bin/sh
# Run the independent comparison on each changed interpreter and program.
set -eu
assets=$1 bin=$2 work=$3
tree=$work/lean
export LEAN_NUM_THREADS=1
lean_run() { lean -j1 -s131072 -M6800 "$@"; }
compare() {
    label=$1
    cases=$2
    log=$tree/$label.comparison
    if (cd "$tree" && LEAN_PATH=$tree lean_run --run DataFullVM.lean "$work/changed/$label") >"$log" 2>&1; then
        echo "Accepted $label" >&2
        exit 1
    fi
    "$bin" "$log" compared "$label" "$cases" >>"$tree/compared.log" ||
        { tail -c 1800 "$log" >&2; exit 1; }
}
while read -r label unused cases; do
    test -n "$unused"
    compare "$label" "$cases" </dev/null
done <"$assets/full.runs"
compare SwappedArms option_take
cat "$tree/compared.log"

