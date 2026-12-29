#!/usr/bin/env bash
# Replay five countdown obligations and their associated execution.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source "$here/execution/replay.sh"
setup_execution loop "$@"
check_interpreter Executed
pkg=$work/loopcheck
artifact=$pkg/target/release/loopcheck
(cd "$work" && native_release new loopcheck)
cp "$here/execution/loop.mkt.in" "$pkg/src/main.mkt"
native_release --package "$pkg" build --release $flag
native_release --package "$pkg" verify $flag "$artifact.ofuda" "$artifact"
(
    unset MAKOTO_AUDIT_GOAL MAKOTO_AUDIT_EVIDENCE MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
    export MAKOTO_AUDIT_PACKAGE=$pkg MAKOTO_AUDIT_TRACE=$work/inventory.json
    "$work/observer" --exact native_proof::audit::export_identity_inventory --ignored
)
"$RECEIPT_IDENTITY" receipt "$artifact.ofuda" "$work/inventory.json" "$formal/Makoto/Prelude.lean" "$artifact.evidence"
release_core Executed "$pkg" "$artifact.ofuda" "$work"
goal=$(jq -er '[.obligations[].id | select(endswith(".assert.1"))] |
    if length == 1 then .[0] else error("expected one assertion") end' "$artifact.ofuda")
for name in Executed Guard Assertion; do
    if [[ $name != Executed ]]; then
        changed=$work/$name
        mkdir -p "$changed/src"
        cp "$pkg/Kamotsu.toml" "$changed/"
        case $name in
            Guard) edit='s/while i > 0/while i > 1/' ;;
            Assertion) edit='s/assert i == 0/assert i == 1/' ;;
        esac
        sed "$edit" "$pkg/src/main.mkt" > "$changed/src/main.mkt"
        status=0
        native_release --package "$changed" check > "$changed/refusal" 2>&1 || status=$?
        if [[ $status != 1 ]] || ! grep -Fq "open obligation \`$goal\`" "$changed/refusal"; then
            cat "$changed/refusal" >&2
            exit 1
        fi
    fi
    prove_execution "$work" Executed "$name" "$work/inventory.json" "$here/LoopExecutionRelease.lean.in" "$goal"
done
echo 'Checked 5 released obligations, the assignment on each back-edge, and the exit assertion for all u32 inputs. Both source edits left the assertion open. Modified Core failed the correspondence proof and its assertion failed in the reference interpreter.'
