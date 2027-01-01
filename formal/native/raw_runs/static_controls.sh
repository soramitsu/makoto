#!/bin/sh
# Recheck the spelling rules in an isolated directory. The deliberately
# changed checker is never used to supply proof evidence.
set -eu
assets=$1 bin=$2 work=$3
tree=$work/lean
rules=$work/rules
plan=$assets/static.controls.json
vm=DataStaticVM.lean
check=DataStaticCheck
export LEAN_NUM_THREADS=1
lean_run() { lean -j1 -s131072 -M6800 "$@"; }
ulimit -s "$(ulimit -H -s)"
mkdir "$rules"
"$bin" "$tree/$check.lean" lean-edit "$plan" SpelledFacts >"$rules/facts"
"$bin" "$rules/facts" lean-edit "$plan" SpelledHoles >"$rules/$check.lean"
"$bin" "$tree/$vm" import-checker >"$rules/$vm"
cd "$rules"
export LEAN_PATH="$rules:$tree"
lean_run -o "$check.olean" "$check.lean" >compile.log 2>&1 ||
    { tail -c 1800 compile.log >&2; exit 1; }
for case in alias_box alias_dropped alias_read alias_write; do
    mkdir "$case"
    path=$work/changed/SpelledPaths/case_$case.accepted
    cp "$path.json" "$path.seen" "$case/"
    if lean_run --run "$vm" "$rules/$case" >"$case.log" 2>&1; then
        echo "Accepted $case" >&2
        exit 1
    fi
    "$bin" "$case.log" rejection "$case" "$case" >>"$tree/stopped.log" ||
        { tail -c 1800 "$case.log" >&2; exit 1; }
done
lean_run --run "$vm" verdicts "$work/generated" >"$tree/spelled.log" 2>&1
lean_run --run "$vm" verdicts "$work/changed/SpelledPaths" >"$tree/agreed.log" 2>&1
cd "$tree"
export LEAN_PATH="$tree"
compare() {
    label=$1 cases=$2
    if lean_run --run "$vm" "$work/changed/$label" >"$label.log" 2>&1; then
        case "$label" in Answer|Steps) echo "Accepted $label" >&2; exit 1;; esac
    else
        case "$label" in Answer|Steps) :;; *) tail -c 1800 "$label.log" >&2; exit 1;; esac
    fi
    "$bin" "$label.log" rejection "$label" "$cases" >>compared.log ||
        { tail -c 1800 "$label.log" >&2; exit 1; }
}
while read -r label cases; do
    if [ "$label" != SpelledPaths ]; then compare "$label" "$cases" </dev/null; fi
done <"$assets/static.runs"
for label in Answer Steps LostDrop; do compare "$label" join_agree; done
cat stopped.log compared.log
