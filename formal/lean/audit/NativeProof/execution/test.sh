#!/usr/bin/env bash
# Fixed projection and interpreter fixtures. The interpreter must reproduce
# every stored observation. branch_execution.sh and loop_execution.sh
# separately rebuild the releases and recheck Lean.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
f=$here/execution/fixture
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-execution.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
source "$here/core_decoder/build.sh"
source "$here/production/tools.sh"
production_observer execution EXECUTION_OBSERVER
if [[ -z ${EXECUTION:-} ]]; then
    build_kernel_tool execution
    EXECUTION=$work/execution/target/debug/execution
fi
reject() {
    if "$EXECUTION" "$@" > "$work/out" 2> "$work/error"; then
        echo "Unexpectedly accepted $1 $2" >&2
        exit 1
    fi
    [[ ! -s $work/out && -s $work/error ]]
}
runtime=$root/crates/makoto-interp/src
rules=("$runtime/value.rs" "$runtime/spec_eval.rs" "$here/runtime_arithmetic/big_binary.rs.in" "$here/runtime_arithmetic/big_shift.rs.in")
"$EXECUTION" rules Executed "$here/execution/Rules.json" "$runtime/exec.rs" "${rules[@]}"
sed 's/Ok(descends(old, new))/Ok(descends(new, old))/' "$runtime/exec.rs" > "$work/order"
reject rules Executed "$here/execution/Rules.json" "$work/order" "${rules[@]}"
for key in Branch Loop; do
    if [[ $key == Branch ]]; then
        original=Branch
        variants=(Branch BranchOperands BranchArm BranchConstant)
        goal='main::compare#s2.assert.1'
        trace=$here/scalar_sources/fixture/guarded.json
        template=$here/BranchRelease.lean.in
        mode=branch
        observed=compare
    else
        original=Executed
        variants=(Executed Guard Assertion)
        goal='main::countdown#s6.assert.1'
        trace=$f/Loop.json
        template=$here/LoopExecutionRelease.lean.in
        mode=loop
        observed=countdown
    fi
    "$EXECUTION" release "$original" "$f/$key.core" "$f/$key.release.json" > "$work/$original.core"
    { cat "$f/$key.core"; echo ' '; } > "$work/changed"
    reject release "$original" "$work/changed" "$f/$key.release.json"
    for name in "${variants[@]}"; do
        if [[ $name != "$original" ]]; then
            "$EXECUTION" mutate "$name" "$work/$original.core" > "$work/$name.core"
        fi
        "$EXECUTION" "$mode" "$name" "$work/$name.core" "$trace" "$template" "$goal" > "$work/$name.lean"
        "$EXECUTION_OBSERVER" "$observed" "$work/$name.core" > "$work/$name.events"
        cmp "$f/$name.events" "$work/$name.events"
        "$EXECUTION" events "$name" "$f/$name.events" "$goal"
        tail -n +2 "$f/$name.events" > "$work/incomplete"
        reject events "$name" "$work/incomplete" "$goal"
    done
done
reject branch Branch "$f/Branch.core" "$here/scalar_sources/fixture/guarded.json" "$here/BranchRelease.lean.in" wrong
reject events Assertion "$f/Assertion.events" wrong
sed 's/"Copy":4/"Copy":3/' "$f/Loop.core" > "$work/slot"
reject loop Executed "$work/slot" "$f/Loop.json" "$here/LoopExecutionRelease.lean.in"
(cd "$work" && shasum -a 256 -c "$f/expected.sha256")
echo 'Matched seven execution proofs and 43 observations of the interpreter. Rejected altered releases, statements and incomplete event streams.'
