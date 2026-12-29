#!/bin/sh
# The manifest check fixes these 19 sources. Each row lists independent
# modules that can run after the preceding rows have passed leanchecker.
set -eu
bin=$1
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
lean_check() {
    "$bin/lean" -j1 -s131072 -DwarningAsError=true "$@"
}
compile() {
    lean_check -o "$1.olean" "$1.lean" >"$1.log" 2>&1 || { tail -c 2500 "$1.log" >&2; return 1; }
    "$bin/leanchecker" "$1"
}
while read -r group; do
    pids=
    result=0
    for name in $group; do
        compile "$name" </dev/null &
        pids="$pids $!"
    done
    for pid in $pids; do wait "$pid" || result=1; done
    test "$result" = 0
    echo "Checked $group"
done <<'PLAN'
Tasks CoreJson SchemaSyntax Cooperative
CoreBytes RawControl CooperativeSchedule CooperativeLife CooperativeCells
Schema RawStep
RawSimulation
RawProgress CooperativeNetwork
RawRun CooperativeCore
RawPackage CooperativeShared
CooperativeBytes
PLAN
lean_check Audit.lean >Audit.log 2>&1 || { tail -c 2500 Audit.log >&2; exit 1; }
if lean_check False.lean >False.log 2>&1; then
    echo 'Lean accepted the false claims' >&2
    exit 1
fi
lean_check --run CooperativeVM.lean tasks.json >../packet/lean.txt 2>&1 ||
    { tail -c 2500 ../packet/lean.txt >&2; exit 1; }
