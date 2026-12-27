#!/usr/bin/env bash
# Reconstruct the immediate unsupported heads and check observed prefixes.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
accept_inventory=1
extra_usage=' [--inventory FILE]'
. "$here/runner/generate.sh"
cp "$root/crates/kamotsu/src/native_proof/lower.rs" "$root/crates/ukehi/src/term.rs" .
"$NATIVE_PROOF_AUDIT" refusals 0 > generated || { echo "Review the changed Ukehi visitor" >&2; exit 1; }
check_source DirectConstructorRefusalSource
if [[ $mutations = 1 ]]; then
    "$NATIVE_PROOF_AUDIT" refusals 1 || { echo "Visitor mutation checks failed" >&2; exit 1; }
fi
if [[ -n $inventory ]]; then
    "$NATIVE_PROOF_AUDIT" inventory > premises.jsonl || { echo "Invalid inventory" >&2; exit 1; }
    cp "$here/direct_constructor_refusal.lean.in" CheckRefusals.lean
    cd "$here/../.."
    observe() {
        lean -DwarningAsError=true --run "$tmp/CheckRefusals.lean" "$tmp/premises.jsonl"
    }
    observe
    if [[ $mutations = 1 ]]; then
        echo '[true,["Forall",[0,["Fixed","x"]],["Int"],["True"]]]' > "$tmp/premises.jsonl"
        if observe > "$tmp/out" 2> "$tmp/error" || ! grep -q 'retained input' "$tmp/error"; then
            echo "Retained quantifier mutation survived" >&2
            exit 1
        fi
    fi
fi
