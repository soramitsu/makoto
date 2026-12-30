# Steps that the drivers for the control flow archives share. Source this
# file after integrated_host.sh and semantics_host.sh. The driver sets
# semantics, integrated, packet, arm, lean, out and archive from its options.
# shellcheck shell=sh disable=SC2154
plan=$here/semantics_extract/plan.json
policy=$here/constraint_guards/profile.json
cases=$here/semantics_records/cases.json

# The pinned digest of one report, by the name of its folder.
report_pin() { jq -r --arg k "$1" '.reports[$k]' "$plan"; }

# authentic FILE LIMIT KIND [COPY] reads a report that the plan pins.
authentic() { proof_archive read "$1" "$2" "$(report_pin "$3")" >"${4:-$work/tmp/authentic}" || exit 1; }

# joint PACKET ARM [BUILD]
# Derive the repaired model and runtime in $work/joint, with armv9.c and lib/.
# A build folder has to match them. Its object becomes $work/joint/armv9.o.
joint() {
    [ ! -d "$work/joint" ] || return 0
    mkdir "$work/joint"
    # joint_stage has its own variable plan.
    pins=$plan
    joint_stage policy "$1" "$2" "$work/joint"
    plan=$pins
    [ -z "${3:-}" ] || joint_verify policy "$3" "$work/joint"
}

# The LLVM text of the model in an extraction archive, as $2.
model_text() {
    restored "$1/armv9.ll.gz" "$2"
    [ "$(sha256 "$2")" = "$(jq -r '.modules["armv9.ll"]' "$plan")" ] || proof_die "$3"
}

# folded FOLDER writes the *.lean files of a folder as one JSON document.
folded() {
    proof_archive modules "$1" >"$work/tmp/folded" || exit 1
    proof_archive compact "$work/tmp/folded" || exit 1
}

# overlaid FILE FILE prints the members of both. The second wins.
overlaid() {
    proof_archive overlay "$1" "$2" >"$work/tmp/overlaid" || exit 1
    proof_archive compact "$work/tmp/overlaid" || exit 1
}

# digests_of FOLDER prints the digest of each module by name.
digests_of() {
    names=$(cd "$1" && printf '%s\n' *.lean | sed 's/[.]lean$//')
    # Module names contain no spaces.
    # shellcheck disable=SC2086
    "$semantics_controls" digests "$1" $names || exit 1
}

# The number of modules in some folders without the repeated names.
distinct() {
    for folder; do ls "$folder"; done | sort -u | grep -c '[.]lean$'
}

# spread FILE POINTER FOLDER writes each member of an object as NAME.lean.
spread() {
    member "$1" "$2" >"$work/tmp/spread"
    jq -r 'keys[]' "$work/tmp/spread" >"$work/tmp/names"
    while read -r name; do
        case $name in ''|*[!A-Za-z0-9_]*) proof_die 'invalid module name' ;; esac
        proof_value "$work/tmp/spread" "/$name" >"$3/$name.lean"
    done <"$work/tmp/names"
}

# recorded_logs MODULES REPORT REASON
# The transcripts in a report must be those of the modules in a folder.
recorded_logs() {
    rm -rf "$work/tmp/recorded_logs"
    proof_archive logs "$1" "$2" "$work/tmp/recorded_logs" >/dev/null 2>&1 || proof_die "$3"
    (proof_validate "$1" "$work/tmp/recorded_logs" && echo "$audited") >"$work/tmp/audited" 2>/dev/null ||
        proof_die "$3"
    audited=$(cat "$work/tmp/audited")
}

# The archives of the decoder and of the flow check. Their 23 modules go to
# $work/parents, with previous.json, pins.json and ExitIndex.lean in $work.
flow_parents() {
    proof_pinned decode "$semantics/decode" "$(report_pin decode)"
    proof_pinned flow "$semantics/flow" "$(report_pin flow)"
    decode=$work/parent/decode/report.json
    flow=$work/parent/flow/report.json
    if [ "$(proof_value "$decode" /integrated)" != "$lookup" ] ||
        [ "$(proof_value "$flow" /parent)" != "$(report_pin ir)" ] ||
        [ "$(proof_value "$flow" /table)" != "$(jq -r .flow "$plan")" ]; then
        proof_die 'mismatched parents'
    fi
    member "$decode" /parents >"$work/pins.json"
    proof_archive read "$integrated/lookup/ExitIndex.lean" 16777216 "$(proof_value "$work/pins.json" /ExitIndex)" \
        >"$work/ExitIndex.lean" || exit 1
    mkdir "$work/parents"
    cp "$work/parent/decode"/*.lean "$work/parents/"
    cp "$work/parent/flow"/*.lean "$work/parents/"
    rm "$work/parents/SemanticsCheck.lean"
    member "$decode" /logs >"$work/tmp/first"
    member "$flow" /logs >"$work/tmp/second"
    overlaid "$work/tmp/first" "$work/tmp/second" >"$work/previous.json"
    [ "$(distinct "$work/parents")" = 23 ] || proof_die 'unexpected parent modules'
    recorded_logs "$work/parents" "$work/previous.json" 'unexpected parent modules'
    [ "$audited" = $(($(proof_json "$decode" /audited)+$(proof_json "$flow" /audited))) ] ||
        proof_die 'unexpected parent modules'
}

# The 37 modules of the return paths in $work/added, with index.json and
# paths.json, the inventory of the functions and its statistics.
flow_paths() {
    authentic "$semantics/ir/report.json" 1048576 ir "$work/tmp/ir"
    proof_archive read "$semantics/ir/flow.bin" 33554432 "$(jq -r .flow "$plan")" >"$work/flow.bin" || exit 1
    mkdir "$work/listing"
    model_text "$semantics/ir" "$work/listing/armv9.ll" 'different LLVM module'
    "$semantics_extract" symbols extracted "$work/listing" "$work/symbols" >"$work/rows.json"
    rm -r "$work/listing"
    if [ "$(sha256 "$work/symbols")" != "$(proof_value "$work/tmp/ir" /symbols)" ] ||
        [ "$(proof_value "$work/tmp/ir" /flow)" != "$(jq -r .flow "$plan")" ]; then
        proof_die 'different LLVM symbols or control-flow artifact'
    fi
    proof_call "$work/tmp/paths" flow_paths "$work/flow.bin" "$work/symbols" "$work/rows.json" \
        "$work/ExitIndex.lean" "$here/flow_paths/Batch.lean.in" "$here/flow_paths/SemanticsLinkRows.lean.in"
    mkdir "$work/added"
    spread "$work/tmp/paths" /0 "$work/added"
    member "$work/tmp/paths" /1 >"$work/index.json"
    member "$work/tmp/paths" /2 >"$work/paths.json"
    cp "$here/SemanticsLinkCode.lean" "$here/SemanticsLink.lean" "$work/added/"
    [ "$(distinct "$work/added")" = 37 ] || proof_die 'wrong generated closure'
}

# The 230 modules below the decoder theorem in $work/base, with
# expected.json. The 19 modules composed from them go to $work/composed and
# the facts for their report to summary.json.
decoder_parents() {
    joint "$packet" "$arm"
    packet_dir=$(absolute "$packet")
    arm_dir=$(absolute "$arm")
    mkdir "$work/base" "$work/dispatch" "$work/composed" "$work/tmp/decoder"
    # terminal_boot.py and dispatch_audit.py have no native replacement yet.
    (cd "$here" && "${PYTHON:-python3.12}" -OBS -c '
import json, sys, dispatch_audit, terminal_boot
from pathlib import Path
packet, arm, model, out = map(Path, sys.argv[1:])
files, logs, doc = terminal_boot.call_inputs(packet, arm)
tables, misses, routes, checked, _ = dispatch_audit.read_generated(model.read_bytes())
source = dispatch_audit.read_source(packet/"inputs/new/arm-v9.4-a")
# The order of the groups affects the generated Lean text.
for name, value in dict(files=files, logs=logs, doc=doc, source=source, tables=source[0],
                        generated=[tables, misses, routes, len(checked)]).items():
    (out/(name+".json")).write_text(json.dumps(value, default=dispatch_audit.asdict, separators=(",", ":")))
' "$packet_dir" "$arm_dir" "$work/joint/armv9.c" "$work/tmp/decoder") || exit 1
    spread "$work/tmp/decoder/files.json" '' "$work/base"

    # The terminal program of the checked decoder.
    authentic "$arm/compiler/terminal/report.json" 1048576 terminal "$work/tmp/terminal"
    member "$work/tmp/terminal" /results >"$work/tmp/results"
    proof_call "$work/tmp/claims" terminal_group call-claims "$work/tmp/results"
    printf '{"results":%s}\n' "$(cat "$work/tmp/results")" >"$work/tmp/first"
    overlaid "$work/tmp/decoder/doc.json" "$work/tmp/first" >"$work/tmp/second"
    member "$work/tmp/terminal" '' >"$work/tmp/first"
    sized "$arm/compiler/terminal/TerminalProgram.lean" 1048576
    cmp -s "$work/tmp/first" "$work/tmp/second" && cmp -s "$work/tmp/sized" "$work/base/TerminalProgram.lean" ||
        proof_die 'different terminal packet'
    overlaid "$work/tmp/decoder/logs.json" "$work/tmp/results" >"$work/tmp/outer"

    # The proofs about the inner decoders.
    proof_pinned lookup "$integrated/lookup" "$lookup"
    [ "$(distinct "$work/parent/lookup")" = 92 ] || proof_die 'different inner modules'
    member "$work/parent/lookup/report.json" /logs >"$work/tmp/inner"
    mkdir "$work/inner"
    cp "$work/parent/lookup"/*.lean "$work/inner/"
    recorded_logs "$work/inner" "$work/tmp/inner" 'inner logs'
    [ "$audited" = "$(proof_json "$work/parent/lookup/report.json" /audited)" ] || proof_die 'inner logs'
    for file in "$work/inner"/*.lean; do
        [ ! -e "$work/base/${file##*/}" ] || proof_die 'different inner modules'
    done
    cp "$work/inner"/*.lean "$work/base/"
    overlaid "$work/tmp/outer" "$work/tmp/inner" >"$work/expected.json"
    digests_of "$work/base" >"$work/tmp/digests"
    if [ "$(jq length "$work/tmp/digests")" != 230 ] ||
        [ "$(jq -c keys "$work/tmp/digests")" != "$(jq -c keys "$work/expected.json")" ]; then
        proof_die 'different base proof closure'
    fi

    # The dispatch model of the policy build.
    source=$work/tmp/decoder/source.json
    generated=$work/tmp/decoder/generated.json
    proof_call "$work/tmp/stats" dispatch_tables compare "$source" "$generated"
    proof_call "$work/tmp/modules" dispatch_tables modules "$source" "$generated"
    spread "$work/tmp/modules" '' "$work/dispatch"
    mv "$work/tmp/decoder/tables.json" "$work/tables.json"
    proof_call "$work/dispatch/DispatchClassification.lean" dispatch_tables classification "$work/tables.json"
    cp "$here/SailFields.lean" "$here/Dispatch.lean" "$here/DispatchExceptions.lean" "$work/dispatch/"
    [ "$(distinct "$work/dispatch")" = 70 ] || proof_die 'changed dispatch model'
    for file in "$work/dispatch"/*.lean; do
        cmp -s "$file" "$work/base/${file##*/}" || proof_die 'changed dispatch model'
    done

    cover=$here/decoder_cover
    proof_call "$work/tmp/composed" decoder_cover "$work/tables.json" "$work/base/InnerJoinRows.lean" \
        "$work/base/TerminalProgram.lean" "$work/base/InnerGuardedRows.lean" "$work/base/InnerReplyRows.lean" \
        "$work/base/InnerBuiltinRows.lean" "$cover/SemanticsDecodeNames.lean.in" \
        "$cover/SemanticsDecodeChunk.lean.in" "$cover/SemanticsDecodeTables.lean.in"
    spread "$work/tmp/composed" '' "$work/composed"
    for name in Index Route Body Step All; do cp "$here/SemanticsDecode$name.lean" "$work/composed/"; done
    [ "$(distinct "$work/composed")" = 19 ] || proof_die 'wrong composed proof count'
    member "$work/tmp/stats" /groups >"$work/tmp/groups"
    jq -n --slurpfile plan "$plan" --slurpfile policy "$policy" --arg lookup "$lookup" \
        --slurpfile rules "$work/joint/rules.json" --slurpfile groups "$work/tmp/groups" \
        --slurpfile parents "$work/tmp/digests" '{terminal: $plan[0].reports.terminal, integrated: $lookup,
        policy_model: $policy[0].model, policy_replies: $rules[0], groups: $groups[0], clauses: 3939,
        terminals: 30, inner: 3909, it_preconditions: 24, calls: 11235, targets: 2573,
        raw_dispatch_modules: 70, parents: $parents[0]}' >"$work/summary.json"
}

# The modules in $work/base must be those that the decoder archive records.
same_parents() {
    folded "$work/base" >"$work/tmp/old"
    folded "$work/parents" >"$work/tmp/parents"
    folded "$work/composed" >"$work/tmp/generated"
    "$semantics_records" parents "$work/tmp/old" "$work/pins.json" "$work/tmp/parents" "$work/tmp/generated" \
        >/dev/null 2>"$work/reason" || proof_die "${1:-$(cat "$work/reason")}"
}

# The transcripts of the link and of the pending exceptions.
component_logs() {
    authentic "$semantics/link/report.json" 2097152 link
    member "$work/tmp/authentic" /logs >"$work/link.logs"
    authentic "$semantics/pending/report.json" 1048576 pending
    member "$work/tmp/authentic" /logs >"$work/pending.logs"
}

# All 292 modules below the reached theorem, in $work/closure.
closure() {
    flow_parents
    flow_paths
    decoder_parents
    same_parents
    mkdir "$work/closure"
    cp "$work/base"/*.lean "$work/closure/"
    cp "$work/parents"/*.lean "$work/closure/"
    cp "$work/added"/*.lean "$work/closure/"
    cp "$here/SemanticsPending.lean" "$here/SemanticsABI.lean" "$work/closure/"
}

# sealed KIND IMPORTS CLAIMS JOBS
# Check the Lean modules in $work/data, record them with the facts in
# $work/stats.json and publish the archive whose digest the plan calls KIND.
# Modules in $work/prior are compiled first. Their transcripts have to match
# $work/prior.json. The false claims must fail after the imports. $program
# is a Lean file that is not a module.
sealed() {
    want=$(report_pin "$1")
    rm -rf "$work/new" "$work/transcripts"
    mkdir "$work/new" "$work/transcripts"
    cp "$work/data"/*.lean "$work/new/"
    [ -z "${program:-}" ] || rm "$work/new/$program"
    if [ -n "$archive" ]; then
        rmdir "$work/transcripts"
        proof_recorded "$archive" "$want"
        proof_logs "$work/tmp/recorded" "$work/new" "$work/transcripts"
    else
        mkdir "$work/sources"
        if [ -d "$work/prior" ]; then cp "$work/prior"/*.lean "$work/sources/"; fi
        for module in "$work/new"/*.lean; do
            [ ! -e "$work/sources/${module##*/}" ] || proof_die 'duplicate proof module'
            cp "$module" "$work/sources/"
        done
        proof_lean "$lean"
        proof_replay "$work/sources" "$work/proof" "$4"
        for module in "$work/new"/*.lean; do
            name=${module##*/}
            mv "$work/proof/logs/${name%.lean}.log" "$work/transcripts/"
        done
        if [ -d "$work/prior" ]; then
            proof_archive modules "$work/proof/logs" .log >"$work/tmp/before" || exit 1
            proof_archive compact "$work/tmp/before" >"$work/tmp/first" || exit 1
            cmp -s "$work/tmp/first" "$work/prior.json" || proof_die 'different parent logs'
        fi
        proof_reject "$work/proof" "$2" "$3"
    fi
    proof_validate "$work/new" "$work/transcripts"
    proof_archive modules "$work/transcripts" .log >"$work/logs.json" || exit 1
    printf '%s\n' "$audited" >"$work/audited.json"
    identity=$(proof_archive seal compact "$work/data" "$work/stats.json" logs "$work/logs.json" \
        audited "$work/audited.json" negative "$3") || exit 1
    echo "Report $identity $audited declarations"
    delivered "$want"
}

# Compare $work/data with the archive or write it to a new folder.
delivered() {
    if [ -n "$archive" ]; then proof_archive publish archive "$archive" "$work/data" "$1" >/dev/null || exit 1
    else
        mkdir -p "$(dirname "$out")"
        proof_archive publish out "$out" "$work/data" "$1" >/dev/null || exit 1
    fi
}

# Lean runs exactly when a new archive is written.
paired() { case ${lean:+l}${out:+o} in l|o) proof_die 'use --lean-bin with --out' ;; esac; }

lookup=$(jq -r .policy.report "$here/operand_audit/stages.json")
