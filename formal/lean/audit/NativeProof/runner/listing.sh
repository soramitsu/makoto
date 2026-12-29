#!/usr/bin/env bash
# Build the source inventory once. The same normalized byte stream supplies
# the Lean lift, all changed lifts and the selected compiled controls.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
key=${1-}
case "$key" in
    source_assumptions) unit=SourceAssumptionRules proof=SourceAssumptions ;;
    countdown_projection) unit=CountdownProjectionSource proof=CountdownProjection mode=0 ;;
    countdown_emitted) unit=CountdownEmittedSource proof=CountdownEmitted mode=1 ;;
    countdown_guard_keys) unit=CountdownGuardObserved mode=2 ;;
    countdown_occurrences) unit=CountdownOccurrenceObserved mode=3 ;;
    carrier_defaults) unit=CarrierDefaultSource proof=CarrierDefaults ;;
    assumption_ledger) unit=AssumptionLedgerSource proof=AssumptionLedger ;;
    loop_cut) unit=LoopCutSource proof=LoopCut ;;
    *) exit 2 ;;
esac
usage() {
    echo "usage: lowering.sh $key [--write]${proof:+ [--mutations]}${extra:-}"
    exit "$1"
}
case "$key" in
    carrier_defaults) extra=' [--declarations]' ;;
    countdown_projection|countdown_emitted|assumption_ledger) extra=' [--compiled]' ;;
esac
shift
write=false
mutations=false
compiled=false
while (( $# )); do
    case "$1" in
        --write) write=true ;;
        --mutations) [[ -n ${proof:-} ]] || usage 2 >&2; mutations=true ;;
        --compiled|--declarations) [[ ${extra:-} = " [$1]" ]] || usage 2 >&2; compiled=true ;;
        -h|--help) usage 0 ;;
        *) usage 2 >&2 ;;
    esac
    shift
done
. "$here/runner/build.sh"
check_lift() {
    if ! "$write"; then diff -u "$here/$unit.lean" 0.lean; fi
}
compile() {
    bash "$here/interpreter_driver.sh" "$1" cargo.jsonl "$2" "$3"
}
cargo_inputs() {
    (cd "$root" && cargo build --locked --offline --message-format=json -p ukehi "$@") > cargo.jsonl
}
ln -s "$root/crates" "$tmp/crates"
cd "$tmp"
if [[ -z ${proof:-} ]]; then
    # Read-only observation of the two points inside Descent. Only the
    # occurrence test uses the extra accessor to the private definition.
    cp "$here/countdown_guard_keys.rs" harness.rs
    cp "$here/runner/$key.lean.in" observed.lean.in
    cargo_inputs
    target=--guard
    if [[ $key = countdown_occurrences ]]; then
        cp "$here/countdown_occurrences.rs" occurrences.rs
        mkdir ukehi
        for file in "$root"/crates/ukehi/src/*; do
            if [[ ${file##*/} != lib.rs ]]; then ln -s "$file" ukehi/; fi
        done
        cat crates/ukehi/src/lib.rs "$here/runner/countdown_accessor.rs.inc" > ukehi/lib.rs
        export CARGO_MANIFEST_DIR="$root/crates/ukehi"
        compile --accessor ukehi/lib.rs libukehi_audit.rlib
        target=--occurrences
    fi
    "$NATIVE_PROOF_AUDIT" countdown "$mode" > main.rs
    compile "$target" main.rs keys
    ./keys > keys.out
    "$NATIVE_PROOF_AUDIT" countdown 4 > 0.lean
    check_lift
    if [[ $key = countdown_occurrences ]]; then
        echo "Compared the admitted two-call recursive declaration, both branch scopes, exact raw recursive arguments, the division variant, and the nondecreasing edit."
    else
        echo "Compared eight compiled guards at both polarities and two typed refusals."
    fi
else
    if [[ -z ${LOWERING_AUDIT:-} ]]; then
        build_audit lowering
        LOWERING_AUDIT="$tmp/lowering/target/debug/lowering_audit"
    fi
    cp "$here/lowering/$key.json" audit.json
    cp "$here/runner/linked.json" .
    "$NATIVE_PROOF_AUDIT" listing 0 > rules
    "$NATIVE_PROOF_AUDIT" listing 1 > first
    : > second
    extract() { "$LOWERING_AUDIT" rules first second "$1"; }
    extract 0 > 0.lean
    check_lift
    case "$key" in
        source_assumptions) echo "Matched 29 front-end rules and the reviewed shape of 117 Rust functions." ;;
        loop_cut) echo "Matched 41 loop cut rules and the reviewed shape of 74 Rust items and 2 complete modules." ;;
        carrier_defaults) extract --refusals ;;
        assumption_ledger)
            (cd crates/makoto-core/src && find . -type f -name '*.rs' -print0) > core.list
            "$NATIVE_PROOF_AUDIT" ledger 0
            extract --refusals
            echo "Refused 24 unexpected Core, ledger or spelling changes." ;;
    esac
    if "$mutations"; then
        count=$(extract --count)
        for ((i=1; i<=count; ++i)); do extract "$i" > "$i.lean"; done
        case "$key" in
            countdown_*|source_assumptions) extract --refusals ;;
            loop_cut)
                [[ $count == 41 ]] || exit 1
                extract --refusals
                echo "Refused 21 unrecognized loop cut changes." ;;
        esac
        bash "$here/run_mutations.sh" "$tmp" "$unit.lean" "$proof" "$unit" "$proof"
        case "$key" in
            countdown_projection) echo "Rejected $count altered traversal witnesses and 24 changes to the projected Core or dispatch shape." ;;
            countdown_emitted) echo "Rejected $count altered traversal rules and 17 changes to recursion, scope, dispatch or closure checks." ;;
            source_assumptions)
                echo "Refused 28 unrecognized front-end changes."
                echo "Each of the $count flag toggles made $proof fail to compile." ;;
            assumption_ledger) echo "Checked $count altered traversal, validation and admission rules." ;;
            loop_cut) echo "Each of the $count flag toggles made $proof fail to compile." ;;
            carrier_defaults) echo "Rejected $count changed semantic choices and 100 altered datatype/term shapes." ;;
        esac
    fi
    if "$compiled"; then
        case "$key" in
            carrier_defaults)
                cargo_inputs
                compile --countdown "$here/carrier_defaults.rs" fixture
                ./fixture "$tmp"
                . "$here/runner/declarations.sh" ;;
            assumption_ledger)
                cargo_inputs -p makoto-front
                cp "$here/assumption_ledger.rs" harness.rs
                "$NATIVE_PROOF_AUDIT" ledger 1 > main.rs
                compile --ledger main.rs observer
                ./observer
                echo "Compiled the original Rust scan and compiler gate and distinguished 23 changed implementations." ;;
            *)
                cargo_inputs
                cp "$here/$key.rs" harness.rs
                "$NATIVE_PROOF_AUDIT" countdown "$mode" > main.rs
                compile --countdown main.rs check
                ./check
                if [[ $key = countdown_projection ]]; then
                    echo "Compiled the production countdown Core walk and rejected $(extract --count) changed Rust implementations."
                else
                    echo "Compiled the complete Rust emitted-term checker and distinguished seven changed walkers."
                fi ;;
        esac
    fi
fi
if "$write"; then cp 0.lean "$here/$unit.lean"; fi
