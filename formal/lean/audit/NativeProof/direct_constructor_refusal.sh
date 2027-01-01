#!/usr/bin/env bash
# Run the term visitor of toolchain/nativeproof on every kind of term, and
# check the omitted premises of a release with the model of its refusals.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
accept_inventory=1
extra_usage=' [--inventory FILE]'
. "$here/runner/generate.sh"
work=$tmp
. "$here/production/tools.sh"
. "$here/runner/copies.sh"
cat "$root/toolchain/nativeproof/np_lower.mkt" "$here/production/refusals.mkt.in" > module
cp module np_lower.mkt
production_observer refusals REFUSALS "np_lower=$tmp/np_lower"
"$REFUSALS" stops > generated
check_source DirectConstructorRefusalSource
if [[ $mutations = 1 ]]; then
    cp "$here/production/refusals.json" audit.json
    compiled_copies visitors observe 6
    echo "Distinguished 6 changed refusal and visit decisions of the term visitor."
fi
if [[ -n $inventory ]]; then
    "$NATIVE_PROOF_AUDIT" inventory > premises.jsonl || { echo "Invalid inventory" >&2; exit 1; }
    "$REFUSALS" probes > probes.jsonl
    cp "$here/direct_constructor_refusal.lean.in" CheckRefusals.lean
    cd "$here/../.."
    observe() {
        lean -DwarningAsError=true --run "$tmp/CheckRefusals.lean" "$tmp/premises.jsonl" "$tmp/probes.jsonl"
    }
    observe
    if [[ $mutations = 1 ]]; then
        echo '[true,["Forall",[0,["Fixed","x"]],["Int"],["True"]]]' > "$tmp/premises.jsonl"
        if observe > "$tmp/out" 2> "$tmp/error" || ! grep -q 'retained input' "$tmp/error"; then
            echo "Retained quantifier mutation survived" >&2
            exit 1
        fi
        : > "$tmp/premises.jsonl"
        echo '[2,["Forall"]]' > "$tmp/probes.jsonl"
        if observe > "$tmp/out" 2> "$tmp/error" || ! grep -q 'another number of visits' "$tmp/error"; then
            echo "A changed number of visits survived" >&2
            exit 1
        fi
    fi
fi
