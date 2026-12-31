# shellcheck shell=sh disable=SC2154,SC2034
# Shell operations that repeat the symbolic readers of the instruction
# handlers on one C model. Source this file after proof_host.sh and
# branch_host.sh. Makoto parses both languages, joins the observations and
# owns the pins. This file only keeps the order of the steps.

# handler_reader VARIABLE PACKAGE sets a variable to an absolute executable.
handler_reader() {
    proof_reader "$2"
    case $reader in /*) ;; *) reader=$PWD/$reader ;; esac
    eval "$1=\$reader"
}

# handler_execute OUTPUT MODE JOBS runs body_execution against Z3.
handler_execute() {
    handler_reader handler_program body_execution
    if ! sh "$here/body_execution/run.sh" "$handler_program" "$2" "$3" >"$1" 2>"$work/reason" || [ ! -s "$1" ]; then
        if [ -s "$work/reason" ]; then cat "$work/reason" >&2; exit 1; fi
        proof_die "invalid symbolic $2"
    fi
}

# handler_determined FILE refuses a temporary of the run-time control. The
# memory reader has no initial value for one. An unreadable file is not a
# file without a match.
handler_determined() {
    status=0
    LC_ALL=C grep -q undefined_int "$1" || status=$?
    [ "$status" = 1 ] || proof_die 'the memory reader cannot initialize a temporary of the control'
}

# handler_scope RELEASE MODEL
# Admit the runtime helpers of the one emission without constant folding.
# Both generated helpers and the runtime have to match the references.
# The other steps see the scope by the cell counts in $work/cells.
handler_scope() {
    proof_call "$work/tmp/scope" reader_checks nofold "$2"
    proof_call "$work/tmp/index" compiler_views index "$2"
    proof_call "$work/tmp/references" reader_checks references
    handler_reader SAIL_LIBRARY sail_library
    export SAIL_LIBRARY
    mkdir "$work/tmp/runtime"
    [ ! -L "$1" ] || proof_die 'linked Sail archive'
    sh "$here/sail_library/stage.sh" "$1" "$work/tmp/runtime/lib" >"$work/tmp/reply" ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    [ -s "$work/tmp/reply" ] || proof_die 'no answer from sail_library'
    for i in 0 1; do
        name=$(jq -r ".helpers[$i]" "$work/tmp/scope")
        jq -ej ".[$i]" "$work/tmp/references" >"$work/tmp/reference" || proof_die 'missing runtime reference'
        proof_call "$work/tmp/helper" body_observations definition "$2" "$work/tmp/index" "$name"
        proof_call "$work/tmp/reply" compiler_views mapping "$work/tmp/reference" "$work/tmp/helper"
    done
    proof_call "$work/tmp/reply" reader_checks runtime "$work/tmp/runtime/lib/sail.c" "$work/tmp/runtime/lib/sail.h"
    jq -acS .cells "$work/tmp/scope" >"$work/cells"
}

# handler_dispatch DIALECT
# Read the six decoders of the source and of the model in $folder.
handler_dispatch() {
    handler_reader SAIL_MASKS sail_masks
    handler_reader SAIL_ARGUMENTS sail_arguments
    handler_reader HIDDEN_GRAPH hidden_graph
    handler_reader DECODER_CONTROLS decoder_controls
    export SAIL_MASKS SAIL_ARGUMENTS HIDDEN_GRAPH DECODER_CONTROLS
    sh "$here/sail_arguments/project.sh" "$folder" "$1" 2>"$work/reason" >/dev/null || {
        cat "$work/reason" >&2
        exit 1
    }
    # The next reader accepts an empty module.
    for group in Reserved DataProcImm BranchExcSys LoadStore DataProcReg DataProcFPSIMD; do
        [ -s "$folder/Sail$group.lean" ] || proof_die 'no answer from decoder_controls'
    done
    proof_call "$folder/projected" sail_arguments projected "$folder"
    jq -acS '.[1]' "$folder/projected" >"$folder/generated"
    proof_call "$folder/slots" sail_arguments slots "$1" "$folder/armv9.c" "$folder/generated"
    jq -ej .HiddenRegisters "$work/proofs" >"$folder/registers" || proof_die 'missing observation HiddenRegisters'
    projection_file "$folder/reserved" "$here/SailReserved.lean" 65536
    proof_call "$folder/sites" sail_handlers sites "$folder/projected" "$folder/reserved" "$folder/registers"
    jq -ac '.[0]' "$folder/projected" >"$folder/source-tables"
    proof_call "$folder/inventory" sail_arguments inventory "$folder/source-tables" "$folder/sites"
    # The reader selects the bodies in the order of the call table.
    jq -acn --slurpfile a "$folder/projected" --slurpfile b "$folder/inventory" \
        '[$a[0][2], $a[0][0], $b[0]]' >"$folder/found"
    echo 'Reconstructed six tables and relative offsets.'
}

# handler_decode [-nofold] compares both decoders at every site.
handler_decode() {
    targets=$here/decode_programs/targets.json enums=$here/decode_programs/enums.json
    # The tags are places in these two lists.
    proof_call "$work/tmp/reply" body_observations lists "$targets" "$enums"
    proof_call "$folder/pairs" body_observations extract "$folder/found" "$targets" "$folder/instrs64.sail" \
        "$folder/armv9.c" "$folder/spans"
    proof_call "$folder/request" body_observations select "$folder/found" "$folder/sites"
    proof_call "$folder/selected" decode_programs select "$folder/request"
    proof_call "$folder/request" body_observations "paths$1" "$enums" "$folder/selected" "$folder/pairs"
    proof_call "$folder/answers" decode_programs paths "$folder/request"
    proof_call "$folder/request" body_observations collect "$targets" "$folder/selected" "$folder/answers" \
        "$folder/pairs"
    proof_call "$folder/collected" decode_programs collect "$folder/request"
    proof_call "$folder/forms" body_observations forms "$folder/collected"
    proof_call "$folder/decode" decode_programs render "$folder/forms"
    echo 'Re-executed both decoders at all 971 sites.'
}

# handler_effects [-nofold] interprets the reached bodies of both languages.
handler_effects() {
    proof_call "$folder/request" body_observations requests "$folder/pairs" "$folder/collected"
    handler_execute "$folder/effects" "effects$1" "$folder/request"
    proof_call "$folder/nodes" body_observations nodes "$folder/effects"
    proof_call "$folder/patterns" effect_terms observe "$folder/nodes"
    proof_call "$work/tmp/reply" body_observations observed "$folder/effects" "$folder/patterns"
    proof_call "$folder/modules" effect_terms modules "$folder/patterns" "$here/EffectLogic.lean" \
        "$here/effect_terms/Pair.lean.in"
    # This report has no separate module for ConditionHolds.
    : >"$folder/none"
    proof_call "$folder/reply" body_observations effects "$here" "$folder/modules" "$folder/none"
    jq -acS 'del(.ConditionObserved)' "$folder/reply" >"$folder/execution"
    proof_call "$folder/evidence" body_observations report "$folder/found" "$folder/pairs" "$folder/collected" \
        "$folder/effects"
    jq -r '"Re-executed \(.unique) requests, \(.paths) paths."' "$folder/evidence"
}

# handler_programs OBSERVATIONS [-nofold]
# Rebuild the memory and branch terms with the requests of the record.
handler_programs() {
    jq -ac --slurpfile o "$1" --slurpfile n "$targets" '
        (.[1] | map({(.[0] | tostring): .[1]}) | add) as $pairs | [range(17; 23) | tostring] as $keys |
        [([$keys[] | {(.): $pairs[.]}] | add), ([$keys[] | {(.): $o[0].execution[$n[0][tonumber - 1]]}] | add)]' \
        "$folder/pairs" >"$folder/transfers"
    if [ -n "$2" ]; then handler_determined "$folder/transfers"; fi
    proof_call "$folder/request" body_observations memory-projections "$folder/transfers"
    handler_execute "$folder/answers" projections "$folder/request"
    proof_call "$folder/memory" body_observations memory-bodies "$folder/transfers" "$folder/answers"

    jq -ac '.[1] | map(select(.[0] < 6) | {(.[0] | tostring): .[1]}) | add' "$folder/pairs" >"$folder/branch-pairs"
    proof_call "$folder/jobs" branch_terms observed "$1" "$folder/branch-pairs"
    handler_execute "$folder/states" "states$2" "$folder/jobs"
    proof_call "$folder/branches" branch_terms programs "$1" "$folder/states"
    echo 'Checked actual memory and branch expressions.'
}

# handler_scratch checks the managed cells of the bodies in $folder.
handler_scratch() {
    [ -z "$1" ] || cp "$work/cells" "$folder/nofold"
    handler_reader DECODE_PROGRAMS decode_programs
    handler_reader BODY_EXECUTION body_execution
    handler_reader SCRATCH_AUDIT scratch_audit
    handler_reader SCRATCH_LAYOUT scratch_layout
    handler_reader SCRATCH_PROGRAMS scratch_programs
    handler_reader SCRATCH_PATHS scratch_paths
    handler_reader READER_CHECKS reader_checks
    export DECODE_PROGRAMS BODY_EXECUTION SCRATCH_AUDIT SCRATCH_LAYOUT SCRATCH_PROGRAMS SCRATCH_PATHS READER_CHECKS
    sh "$here/body_scratch.sh" --inputs "$folder" --out "$folder/scratch" --controls >/dev/null || exit 1
    jq -c '.static_cells | {sail_int, lbits}' "$folder/scratch" >"$folder/cells"
    text=$(probe_text "$folder/cells") || exit 1
    echo "Checked scratch lifetimes: $text"
}

# handler_helpers SAIL
# Check the address and alignment helpers and every transfer size.
handler_helpers() {
    proof_call "$folder/helpers" memory_helpers sources "$1/v8_base.sail" "$1/builtins.sail" "$1/prelude.sail"
    proof_call "$folder/groups" body_observations memory-groups "$folder/helpers" "$folder/armv9.c" "$folder/spans"
    i=0
    for name in offsets alignment; do
        proof_call "$folder/request" body_observations memory-trees "$folder/groups" "$i"
        handler_execute "$folder/trees" definitions "$folder/request"
        proof_call "$folder/$name" memory_helpers "$name" "$folder/trees"
        i=$((i+1))
    done
    proof_call "$folder/base" body_observations memory-base "$1/v8_base.sail" "$folder/armv9.c" "$folder/spans"
    if [ -s "$work/cells" ]; then handler_determined "$folder/base"; fi
    # The unedited helpers must have the alignment profile of the retail run.
    proof_call "$folder/controls" sail_packets profile 20069980
    proof_call "$folder/retail" sail_packets controls "$folder/controls"
    proof_call "$folder/request" body_observations memory-profile "$folder/base" "$folder/retail"
    handler_execute "$folder/answers" profiles "$folder/request"
    proof_call "$work/tmp/reply" body_observations memory-profiled "$folder/answers"
    proof_call "$folder/request" body_observations memory-cases "$folder/base"
    handler_execute "$folder/answers" partitions "$folder/request"
    proof_call "$folder/parts" body_observations memory-partitions "$folder/answers"
}

# handler_observe OBSERVATIONS CODE SAIL MODEL DIALECT OUTPUT
# OBSERVATIONS is the authenticated record of the parent, CODE the pinned
# instruction source, SAIL its folder and DIALECT the exit convention of
# MODEL: 0 for the snapshot and 1 for a fresh emission. The proof sources
# are in $work/proofs.
handler_observe() {
    folder=$work/handler
    rm -rf "$folder"
    mkdir "$folder"
    nofold=
    if [ -s "$work/cells" ]; then nofold=-nofold; fi
    cp "$4" "$folder/armv9.c"
    cp "$2" "$folder/instrs64.sail"
    proof_call "$folder/spans" hidden_sources index "$folder/armv9.c"
    handler_dispatch "$5"
    handler_decode "$nofold"
    handler_effects "$nofold"
    handler_programs "$1" "$nofold"
    handler_scratch "$nofold"
    handler_helpers "$3"

    jq -acSn --slurpfile dispatch "$folder/projected" --slurpfile decode "$folder/decode" \
        --slurpfile execution "$folder/execution" --slurpfile memory "$folder/memory" \
        --slurpfile branch "$folder/branches" --rawfile offsets "$folder/offsets" --slurpfile parts "$folder/parts" '
        {dispatch: ($dispatch[0][2] | del(.SailReserved)), decode: $decode[0], execution: $execution[0],
         memory: {MemoryCallsObserved: $memory[0][0]}, branch: {BranchOperandsObserved: $branch[0][0]},
         offsets: {MemoryCallsOffsets: $offsets}, parts: {MemoryCallsPartRows: $parts[0][0]}}' >"$folder/files"
    proof_call "$folder/exports" sail_handlers exports "$work/proofs" "$folder/files"
    cases=$(cat "$folder/alignment") || exit 1
    case $cases in *[!0-9]*) proof_die 'invalid alignment cases' ;; esac
    transfers=$(jq '.[2]' "$folder/parts") || exit 1
    echo "Checked $cases alignment cases and $transfers memory transfers."
    jq -acSn --slurpfile dispatch "$folder/slots" --slurpfile scratch "$folder/scratch" \
        --slurpfile predicates "$folder/alignment" --slurpfile parts "$folder/parts" \
        --slurpfile states "$folder/states" --slurpfile observations "$folder/evidence" \
        --slurpfile exports "$folder/exports" --slurpfile branch "$folder/branches" '
        {dispatch: $dispatch[0], scratch: $scratch[0], predicates: $predicates[0], transfers: $parts[0][2],
         z3: $states[0][0], observations: $observations[0], exports: $exports[0],
         branch_paths: $branch[0][1]}' >"$folder/packet"
    proof_call "$folder/report" sail_handlers report "$1" "$folder/packet" "$folder/reserved" \
        "$folder/armv9.c" "$folder/instrs64.sail"
    branch_canonical "$folder/report" "$6"
    rm -rf "$folder"
}
