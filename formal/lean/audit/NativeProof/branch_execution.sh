#!/usr/bin/env bash
# Prove the reached assertion for all signed input pairs.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source "$here/execution/replay.sh"
setup_execution branch "$@"
check_interpreter Branch
dir=$work/guarded
if [[ -n $qualified ]]; then
    cp -R "$qualified" "$dir"
else
    qualify_receipt guarded 'main::compare#s2.assert.1'
fi
pkg=$dir/mixedcheck
archive=$pkg/target/release/mixedcheck.ofuda
goal=$(jq -er 'if (.obligations | length) == 1 then .obligations[0].id else error("expected one assertion") end' "$archive")
release_core Branch "$pkg" "$archive" "$dir"
for name in Branch BranchOperands BranchArm BranchConstant; do
    prove_execution "$dir" Branch "$name" "$dir/trace.json" "$here/BranchRelease.lean.in" "$goal"
done
echo 'Proved the reached Core assertion for every pair of i32 arguments from its native receipt. Swapped operands, the opposite branch and a changed assertion failed correspondence.'
