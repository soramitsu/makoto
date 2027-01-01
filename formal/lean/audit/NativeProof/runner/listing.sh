#!/usr/bin/env bash
# Build the source inventory once. The same normalized byte stream supplies
# the Lean lift, all changed lifts and the selected compiled controls.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
key=${1-}
case "$key" in
    source_assumptions) unit=SourceAssumptionRules proof=SourceAssumptions ;;
    countdown_projection) unit=CountdownProjectionSource proof=CountdownProjection ;;
    countdown_emitted) unit=CountdownEmittedSource proof=CountdownEmitted ;;
    countdown_guard_keys|countdown_occurrences) exec bash "$here/runner/countdown.sh" "$@" ;;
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
cd "$tmp"
if [[ -z ${LOWERING_AUDIT:-} ]]; then
    build_audit lowering
    LOWERING_AUDIT="$tmp/lowering/target/debug/lowering_audit"
fi
cp "$here/lowering/$key.json" audit.json
: > second
case "$key" in
    countdown_*)
        cp audit.json rules
        cp "$root/toolchain/obligations/ob_schemas.mkt" first
        for part in obligations/ob_term image/core_ids nativeproof/np_map nativeproof/np_num nativeproof/np_term \
            obligations/ob_spec obligations/ob_render; do cat "$root/toolchain/$part.mkt"; done > second ;;
    source_assumptions|assumption_ledger|loop_cut|carrier_defaults)
        # The modules that the rules name, each after a line with its path.
        cp audit.json rules
        sed -n 's|^ *"path": "\(toolchain/[^"]*\)".*|\1|p' audit.json | sort -u > modules
        while IFS= read -r path; do
            printf '\001%s\n' "$path"
            cat "$root/$path"
        done < modules > first ;;
esac
extract() { "$LOWERING_AUDIT" rules first second "$1"; }
extract 0 > 0.lean
check_lift
case "$key" in
    source_assumptions) echo "Matched 29 front-end rules and the reviewed shape of 212 items of the toolchain." ;;
    loop_cut) echo "Matched 41 loop cut rules and the reviewed shape of 98 items and 2 complete modules of the toolchain." ;;
    carrier_defaults) extract --refusals ;;
    assumption_ledger)
        extract --carriers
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
            echo "Refused 47 unrecognized front-end changes."
            echo "Each of the $count flag toggles made $proof fail to compile." ;;
        assumption_ledger) echo "Checked $count altered traversal, validation and admission rules." ;;
        loop_cut) echo "Each of the $count flag toggles made $proof fail to compile." ;;
        carrier_defaults) echo "Rejected $count changed semantic choices and 119 altered datatype/term shapes." ;;
    esac
fi
if "$compiled"; then
    case "$key" in
        carrier_defaults)
            work=$tmp
            . "$here/production/tools.sh"
            production_observer declarations DECLARATIONS
            "$DECLARATIONS"
            . "$here/runner/declarations.sh" ;;
        assumption_ledger) . "$here/runner/ledger.sh" ;;
        *)
            work=$tmp
            . "$here/production/tools.sh"
            . "$here/runner/copies.sh"
            schemas_module
            if [[ $key = countdown_projection ]]; then
                compiled_copies projection observe_source 10
                echo "Ran the reader of recursive declarations over Core and distinguished ten changed readers."
            else
                compiled_copies emitted observe_emitted 7
                echo "Ran the walk over emitted terms and distinguished seven changed walks."
            fi ;;
    esac
fi
if "$write"; then cp 0.lean "$here/$unit.lean"; fi
