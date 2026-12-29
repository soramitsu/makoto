#!/bin/sh
# A validator change must still run the independent VM. An edited
# observation must fail it for the named group, goal or record.
set -eu
family=$1 assets=$2 bin=$3 work=$4
case "$family" in
    values) vm=DataCallVM.lean;;
    loans|slices|vectors) vm=DataLoanVM.lean;;
    *) exit 1;;
esac
cd "$work/lean"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
while read -r mode label cases; do
    code=0
    lean -j1 -s131072 -M6800 --run "$vm" "$work/changed/$label" </dev/null >"$label.log" 2>&1 || code=$?
    case "$mode" in
        validator) test "$code" = 0 || { tail -c 1600 "$label.log" >&2; exit 1; };;
        record) test "$code" != 0 || { echo "Accepted $label" >&2; exit 1; };;
        *) exit 1;;
    esac
done <"$assets/$family.runs"
while read -r mode label cases; do
    "$bin" "$label.log" "call-$mode" "$label" "$cases" >>compared.log ||
        { tail -c 1600 "$label.log" >&2; exit 1; }
done <"$assets/$family.runs"
cat compared.log
