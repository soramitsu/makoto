#!/bin/sh
# Check the joint shift and MOPS projections, the A32 effects, the scalar
# executions and the memory trials of the two joint Arm builds. The readers
# named below own every decision about a body or a trial. This script
# passes their documents on, runs the linked programs and Lean and compares
# the archive.
set -eu
# Bash ignores a failure inside $( ) unless it follows POSIX.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: integrated_proof.sh --packet DIR --arm DIR --effects DIR [--jobs N] OUTPUT'
    echo '       integrated_proof.sh --run-a32 --packet DIR --arm DIR --root DIR --operands DIR'
    echo '                           --inner DIR [--object FILE --gmp DIR --clang FILE] OUTPUT'
    echo '       integrated_proof.sh --run-scalars --packet DIR --arm DIR --effects DIR'
    echo '                           --integrated DIR [--build DIR --gmp DIR] OUTPUT'
    echo '       integrated_proof.sh --run-memory --packet DIR --arm DIR (--effects DIR [--build DIR]'
    echo '                           | --choices DIR [--jobs N]) [--policy-build DIR --gmp DIR] OUTPUT'
    echo 'OUTPUT is --archive DIR, or --out DIR --lean-bin DIR.'
}
# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
stage=$work/stage
data=$work/data
mkdir "$stage"
bindings=$here/a32_bindings/bindings.json
scalar=$here/scalar_selection/profile.json
memory=$here/memory_receipt/profile.json
choices=$here/choice_trials/choices.json

# source_file NAME prints the path of a checked Arm source.
source_file() {
    printf '%s/arm/%03d' "$stage" "$(jq --arg name "$1" 'index($name)+1' "$stage/names.json")"
}

# The helpers that both A32 readers use, as $stage/helpers.{sail,c}.
a32_helpers() {
    { cat "$(source_file src/builtins.sail)"; echo; cat "$(source_file src/v8_base.sail)"; } >"$stage/base.sail"
    proof_call "$stage/helpers.sail" a32_reader sources "$stage/base.sail" "$(source_file src/prelude.sail)"
    jq -c 'keys_unsorted+["__id"]' "$stage/helpers.sail" >"$stage/helpers.names"
    model_bodies "$stage/helpers.c" "$stage/helpers.names" "$1" "$2"
}

# a32_arithmetic OUTPUT SAIL C
a32_arithmetic() {
    set -- "$1" "$2" "$3" "$1.part"
    proof_call "$4.text" json_packets text "$2" /AddWithCarry
    helper_tree "$4.sail" AddWithCarry "$4.text" false :flat-s
    for helper in IsZero IsZeroBit AddWithCarry; do
        proof_call "$4.text" json_packets text "$3" "/$helper"
        printf 'z%s' "$helper" >"$4.key"
        proof_call "$4.$helper" helper_syntax "$4.key" "$4.text"
    done
    json "$4.request" '[$1/IsZero,$1/IsZeroBit,$2/1,$2/2,$3,$4,$5]' "$2" "$4.sail" \
        "$4.IsZero" "$4.IsZeroBit" "$4.AddWithCarry"
    proof_call "$1" a32_reader arithmetic "$4.request"
    rm "$4".*
}

# a32_shifts OUTPUT SAIL C
a32_shifts() {
    selector=$(proof_value "$2" /Bit) || exit 1
    [ "$selector" = 'function Bit(b) = b[0]' ] || refuse 'wrong source bit selector'
    proof_json "$bindings" /shifts >"$1.names"
    jq -c '.+["Bit","__id"]' "$1.names" >"$1.compiled"
    paired_helpers "$1" shifts "$2" "$3" "$1.names" "$1.compiled"
    rm "$1.names" "$1.compiled"
}

# a32_project OUTPUT KEY SIGNATURE SAIL C projects one instruction.
a32_project() {
    set -- "$1" "$2" "$3" "$4" "$5" "$1.part"
    { printf 'function __body() = {' && cat "$4" && printf '}'; } >"$6.text" || exit 1
    helper_tree "$6.sail" __body "$6.text" false :flat-s
    proof_call "$6.prepared" a32_reader prepare "$5"
    printf '%s' "$2" >"$6.key"
    proof_call "$6.c" helper_syntax "$6.key" "$6.prepared"
    json "$6.request" "[\"$2\",\$1,\$2/2,\$3]" "$3" "$6.sail" "$6.c"
    proof_call "$1" a32_reader project "$6.request"
    rm "$6".*
}

# Select the flag writers, project each on both sides and join the calls.
a32_inputs() {
    proof_pinned operands "$opt_root/execution-operands" "$(stage_pin operands/report)"
    proof_pinned sites "$opt_operands/sites" "$(stage_pin sites/report)"
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$(stage_pin formals/report)"
    proof_pinned join "$opt_inner/join" "$(stage_pin join/report)"
    proof_pinned effects "$opt_inner/effects" "$(stage_pin effects/report)"
    for file in "$parent"/sites/*.lean "$parent/sites/labels.json" "$parent/sites/sites.json"; do
        cmp -s "$file" "$parent/join/${file##*/}" || proof_die 'different site dependencies'
    done
    for file in ExecutionRows.lean ExecutionOperands.lean; do
        cmp -s "$parent/operands/$file" "$parent/sites/$file" || proof_die 'different site dependencies'
    done
    arm_sources "$opt_packet" "$stage"
    effect_declarations "$stage"
    same "$(stage_pin formals/model)" "$(joint_pin combined original)" || proof_die 'wrong C model'
    arm_model "$opt_arm" "$stage"
    signatures=$parent/formals/signatures.json
    jq -c --slurpfile plan "$bindings" '[to_entries[]|select(.value.file==$plan[0].file)|.key]' \
        "$signatures" >"$stage/scope"
    proof_call "$stage/c.json" joint_build bodies "$stage/scope" "$stage/original.spans" "$stage/original.c"
    proof_call "$stage/rows" json_packets rows "$stage/scope" "$stage/declarations.json#/0" \
        "$stage/declarations.json#/3" "$stage/declarations.json#/4" "$stage/c.json"
    proof_call "$stage/lines" json_packets lines "$stage/rows"
    effect_named "$stage/scope" "$stage/lines" "$stage/bodies"
    json "$stage/request" '[$1,$2,$3]' "$signatures" "$stage/bodies" "$parent/effects/targets.json"
    proof_call "$stage/selected" a32_bindings select "$bindings" "$stage/request"
    a32_rows
    json "$stage/request" '[$1,$2,$3,$4,$5,$6]' "$stage/rows.json" "$parent/join/headers.json" \
        "$parent/join/labels.json" "$parent/join/sites.json" "$parent/operands/positions.json" \
        "$parent/formals/sites.json"
    proof_call "$stage/calls" a32_bindings bind "$bindings" "$stage/request"
    a32_helpers "$stage/original.spans" "$stage/original.c"
    jq -c '.boundary+.unknown' "$bindings" >"$stage/boundary.names"
    model_bodies "$stage/boundary.c" "$stage/boundary.names" "$stage/original.spans" "$stage/original.c"
    json "$stage/request" '[$1,$2,[$3,$4]]' "$stage/selected" "$stage/rows.json" "$stage/helpers.sail" \
        "$stage/helpers.c"
    proof_call "$stage/facts" a32_bindings report "$bindings" "$stage/request"
    proof_call "$stage/boundary" a32_bindings boundary "$bindings" "$stage/boundary.c" "$stage/source.sail"
}

# The examples stay in $stage/examples for the controls.
a32_rows() {
    proof_call "$stage/selected.rows" json_packets lines "$stage/selected" /0
    mkdir "$stage/examples"
    set --
    while read -r row; do
        example=$stage/examples/$(printf %03d "$#")
        printf '%s\n' "$row" >"$example.row"
        key=$(proof_value "$example.row" /0)
        printf '%s' "$key" >"$example.key"
        proof_json "$signatures" "/$key" >"$example.signature"
        proof_call "$example.sail" json_packets text "$stage/bodies" "/$key/2"
        proof_call "$example.c" json_packets text "$stage/bodies" "/$key/3"
        a32_project "$example.projection" "$key" "$example.signature" "$example.sail" "$example.c"
        json "$example.bodies" '{"sailBody":$1/1,"cBody":$1/2}' "$example.row"
        proof_call "$example.json" json_packets merge "$example.projection" "$example.bodies"
        set -- "$@" "$example.json"
    done <"$stage/selected.rows"
    proof_archive array "$@" >"$stage/rows.json"
}

# Every edit of an instruction, a helper or the runtime must be refused.
a32_controls() {
    set --
    for example in "$stage"/examples/*.row; do
        example=${example%.row}
        json "$example.pair" '[%1,%2]' "$example.sail" "$example.c"
        set -- "$@" "$example.pair"
    done
    proof_archive array "$@" >"$stage/pairs"
    json "$stage/request" '[$1,[$2,$3]]' "$stage/pairs" "$stage/helpers.sail" "$stage/helpers.c"
    proof_call "$stage/changed" a32_bindings controls "$bindings" "$stage/request"
    proof_call "$stage/changes" json_packets lines "$stage/changed"
    while read -r row; do
        printf '%s\n' "$row" >"$stage/change"
        control a32_control
        [ "$accepted" = false ] || proof_die "accepted $(proof_value "$stage/change" /1)"
        rm -f "$stage"/control.*
    done <"$stage/changes"
    { cat "$stage/lib/sail.c"; printf ' '; } >"$stage/changed.c"
    refuses a32_runtime repair "$stage/changed.c" || proof_die 'accepted runtime'
    jq -c '[.[][1]]|group_by(.)|map({(.[0]):length})|add+{runtime:1}' "$stage/changed" >"$stage/controls"
    [ "$(jq -c '[([.[]]|add),.runtime]' "$stage/controls")" = '[357,1]' ] || proof_die 'different mutation coverage'
}
a32_control() {
    side=$(proof_json "$stage/change" /2)
    proof_call "$stage/control.edit" json_packets text "$stage/change" /4
    name=$(proof_json "$stage/change" /3)
    if [ "$name" = null ]; then
        index=$(proof_json "$stage/change" /0)
        example=$stage/examples/$(printf %03d "$index")
        key=$(cat "$example.key")
        cp "$example.sail" "$stage/control.0"
        cp "$example.c" "$stage/control.1"
        cp "$stage/control.edit" "$stage/control.$side"
        a32_project "$stage/control.reply" "$key" "$example.signature" "$stage/control.0" "$stage/control.1"
        return
    fi
    name=$(proof_value "$stage/change" /3)
    cp "$stage/helpers.sail" "$stage/control.0"
    cp "$stage/helpers.c" "$stage/control.1"
    json "$stage/control.part" "{\"$name\":%1}" "$stage/control.edit"
    proof_call "$stage/control.merged" json_packets merge "$stage/control.$side" "$stage/control.part"
    mv "$stage/control.merged" "$stage/control.$side"
    if [ "$name" = AddWithCarry ]; then a32_arithmetic "$stage/control.reply" "$stage/control.0" "$stage/control.1"
    else a32_shifts "$stage/control.reply" "$stage/control.0" "$stage/control.1"
    fi
}

# A32 data-processing effects and a separately checked Sail 0.19 shift runtime.
a32() {
    host_options 'packet arm root operands inner object gmp clang lean-bin out archive' '' \
        'packet arm root operands inner' "$@"
    if [ -n "$opt_out" ] && { [ -z "$opt_object" ] || [ -z "$opt_gmp" ] || [ -z "$opt_lean_bin" ]; }; then
        misuse 'fresh replay requires --object, --gmp and --lean-bin'
    fi
    a32_inputs
    a32_arithmetic "$stage/addition" "$stage/helpers.sail" "$stage/helpers.c"
    a32_shifts "$stage/wires" "$stage/helpers.sail" "$stage/helpers.c"
    boot_library "$opt_packet" "$stage/lib"
    proof_call "$data/arith-shiftr.patch" a32_runtime patch "$stage/lib/sail.c"
    a32_controls
    for file in "$parent"/join/*.lean; do proof_place "$file" "${file##*/}"; done
    for name in $(jq -r '.modules[]' "$bindings"); do proof_place "$here/$name.lean" "$name.lean"; done
    proof_call "$data/EffectA32Rows.lean" wire_tables program "$stage/wires" \
        "$here/wire_tables/EffectA32Rows.lean.in" "$stage/rows.json" "$stage/calls"
    pin=$(proof_value "$bindings" /report)
    if [ -n "$opt_archive" ]; then
        proof_recorded "$opt_archive" "$pin"
        cp "$work/tmp/recorded" "$stage/recorded"
        proof_logs "$stage/recorded" "$data" "$work/logs"
        proof_json "$stage/recorded" /executables >"$stage/executables"
    else
        proof_lean "$opt_lean_bin"
        mkdir "$stage/modules"
        cp "$data"/*.lean "$stage/modules/"
        proof_replay "$stage/modules" "$work/proof" 1
        mv "$work/proof/logs" "$work/logs"
    fi
    modules=$(find "$data" -name '*.lean' | wc -l)
    proof_validate "$data" "$work/logs"
    [ "$((modules)) $audited" = '37 342' ] || proof_die 'different proof dependency count'
    a32_trials
    a32_receipt
    deliver "$pin"
    echo 'Checked 68 A32 targets, 146 conditional sites, 675 arguments, 1,025 shifts,' \
        '357 controls, 78,128 clamped native returns, 28 blocked constraints,' \
        "one baseline ASR regression and $audited proof dependencies. $pin"
}

# Run the same requests with the released and the repaired shift runtime.
a32_trials() {
    model_layout "$stage/original.c" "$stage/abi"
    proof_call "$data/trial.c" a32_trials harness "$stage/rows.json" "$stage/original.c" "$stage/abi" \
        "$here/a32_trials/Headers.c.in" "$here/a32_trials/Main.c.in"
    for name in baseline clamped; do
        mkdir "$stage/$name"
        a32_cases "$name" "$stage/rows.json" "$stage/$name"
        if [ "$name" = clamped ]; then
            counts='{"blocked":28,"normal":77680,"pc":448}'
            repaired=repaired
        else
            counts='{"blocked":28,"excluded":7360,"normal":70319,"pc":448,"regression":1}'
            repaired=
        fi
        [ "$(proof_archive compact "$stage/$name/metadata")" = "$counts" ] || proof_die 'different native domain'
        if [ -n "$opt_archive" ]; then take "$opt_archive/$name.bin" "$data/$name.bin" 16777216
        else
            boot_link "$opt_packet" "$opt_object" "$opt_gmp" "${opt_clang:-/usr/bin/clang}" trial \
                "$data/trial.c" "$stage/$name/inputs" "$data/$name.bin" "$repaired"
            printf '"%s"\n' "$linked" >"$stage/$name/program"
        fi
        proof_call "$stage/$name/verdict" a32_trials compare "$stage/$name/labels" "$data/$name.bin" \
            "$stage/$name/answers"
        [ "$(cat "$stage/$name/verdict")" = ok ] || proof_die 'A32 native disagreement'
        json "$stage/$name/facts" "{\"counts\":\$1,\"inputs\":#2,\"bytes\":$(($(wc -c <"$data/$name.bin")))}" \
            "$stage/$name/metadata" "$stage/$name/inputs"
    done
    [ -n "$opt_archive" ] ||
        json "$stage/executables" '{"baseline":$1,"clamped":$2}' "$stage/baseline/program" "$stage/clamped/program"
}

a32_receipt() {
    jq -c 'map(.target)' "$stage/rows.json" >"$stage/targets"
    json "$stage/tables" '{"targets":$1,"rows":$2,"calls":$3,"addition":$4,"wires":$5}' "$stage/targets" \
        "$stage/rows.json" "$stage/calls" "$stage/addition" "$stage/wires"
    spread "$stage/tables" "$data"
    printf '{"model":"%s","object":"%s","signatures":"%s","operands":"%s","sites":"%s","join":"%s","earlier":"%s"}\n' \
        "$(stage_pin formals/model)" "$(proof_value "$effect_plan" /object)" "$(stage_pin formals/report)" \
        "$(stage_pin operands/report)" "$(stage_pin sites/report)" "$(stage_pin join/report)" \
        "$(stage_pin effects/report)" >"$stage/parents"
    jq -c --slurpfile joint "$(joint_profile combined)" '.runtime+{"sail.c":$joint[0].originalRuntime}' \
        "$(joint_profile policy)" >"$stage/runtime"
    json "$stage/more" "{\"file\":\$1/file,\"targets\":$(proof_archive count "$stage/rows.json"),
        \"excluded\":\$1/vmrs,\"calls\":$(proof_archive count "$stage/calls"),\"programs\":57,\"arguments\":675,
        \"native\":{\"baseline\":\$2,\"clamped\":\$3},\"executables\":\$4,\"runtime\":\$5,
        \"corrected\":\$6/runtime/sail.c,\"controls\":\$7,\"normal_shifts\":1025,\"rejected_rrx\":255,
        \"modules\":$((modules)),\"boundary\":\$8}" "$bindings" "$stage/baseline/facts" "$stage/clamped/facts" \
        "$stage/executables" "$stage/runtime" "$(joint_profile policy)" "$stage/controls" "$stage/boundary"
    proof_call "$stage/report" json_packets merge "$stage/facts" "$stage/parents" "$stage/more"
    proof_archive modules "$work/logs" .log >"$work/logs.json"
    printf '%s' "$audited" >"$work/tmp/audited.json"
    proof_archive seal pretty "$data" "$stage/report" logs "$work/logs.json" \
        audited "$work/tmp/audited.json" >/dev/null || exit 1
}

# trace_bodies LANGUAGE NAMES TEXTS OUTPUT writes one normalized trace for
# each name after the check of its reply scope.
trace_bodies() {
    effect_trees "$1" "$3" "$4.trees"
    proof_call "$4.keys" json_packets keys "$3"
    effect_named "$4.keys" "$4.trees" "$4.tree"
    effect_terms "$1" "$stage" "$2" "$4.tree" "$4.terms"
    proof_call "$4.scopes" json_packets rows "$2" "@$stage/signatures.json#/parameters" "+$4.terms#/1"
    proof_call "$4.checked" effect_scope scope "$4.scopes"
    proof_call "$4.rows" json_packets rows "$2" - "+$4.terms#/1"
    proof_call "$4" json_packets object "$4.rows"
    rm "$4.trees" "$4.keys" "$4.tree" "$4.terms" "$4.terms.reply" "$4.scopes" "$4.checked" "$4.rows"
}

# The archived dictionary of operations and writes.
trace_words() {
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$(stage_pin formals/report)"
    proof_pinned graph "$opt_effects/graph" "$(effect_pin graph)"
    proof_pinned values "$opt_effects/values" "$(effect_pin values)"
    cp "$parent/formals/signatures.json" "$stage/signatures.json"
    jq -c '[.[]|select(startswith("store ")|not)]' "$parent/graph/keys.json" >"$stage/operations"
    json "$stage/words" '{"names":$1,"writes":$2}' "$stage/operations" "$parent/graph/writes.json"
}

# scalar_calls PROGRAMS OUTPUT lists the helpers that each program calls.
scalar_calls() { proof_call "$2" choice_trials calls "$1"; }

scalar_programs() {
    trace_words
    take "$opt_integrated/targets.csv" "$stage/inventory" 2097152 "$(proof_value "$scalar" /inventory)"
    proof_call "$stage/reply" scalar_selection pool "$scalar" "$stage/inventory"
    proof_call "$stage/pool" json_packets keys "$stage/reply"
    proof_call "$stage/rows" json_packets rows "$stage/pool" - "$parent/values/targets.json"
    proof_call "$stage/pooled" json_packets object "$stage/rows"
    scalar_calls "$stage/pooled" "$stage/calls"
    proof_call "$stage/chosen" scalar_selection select "$scalar" "$stage/inventory" "$stage/calls"
    proof_call "$stage/selected" json_packets keys "$stage/chosen"
    effect_declarations "$stage"
    enums=$here/scalar_samples/enums.json
    base=$(source_file src/v8_base.sail)
    jq -c 'map(.[0])' "$enums" >"$stage/enum"
    proof_call "$stage/carriers" execution_abi enums "$stage/enum" "$base" "$model"
    json "$stage/request" '[$1,$2]' "$enums" "$stage/carriers"
    proof_call "$stage/ordinals" scalar_selection ordinals "$scalar" "$stage/request"
    proof_call "$stage/rows" json_packets rows "$stage/selected" - "$stage/declarations.json#/4"
    proof_call "$stage/sail.json" json_packets object "$stage/rows"
    proof_call "$stage/c.json" joint_build bodies "$stage/selected" "$spans" "$model"
    trace_bodies sail "$stage/selected" "$stage/sail.json" "$stage/sail.traces"
    trace_bodies c "$stage/selected" "$stage/c.json" "$stage/c.traces"
    proof_call "$stage/rows" json_packets rows "$stage/selected" "$stage/signatures.json#/parameters" \
        "$stage/sail.json" "$stage/c.json" "$stage/sail.traces" "$stage/c.traces" "$parent/values/targets.json"
    proof_call "$stage/lines" json_packets lines "$stage/rows"
    effect_named "$stage/selected" "$stage/lines" "$stage/bodies"
    json "$stage/request" '[$1,$2]' "$stage/chosen" "$stage/bodies"
    proof_call "$stage/reply" scalar_selection readback "$scalar" "$stage/request"
    proof_split "$stage/reply" "$stage/index" "$stage/wire"
}

# scalar_compare OUTPUT TEXTS true|false MODE evaluates one helper table.
scalar_compare() {
    jq -c --argjson compiled "$3" '[keys_unsorted[]|select($compiled or .!="RBankSelect")]' "$2" >"$1.names"
    helper_program "$1.program" "$1.names" "$2" "$3" scalar-prepare
    json "$1.request" "[$3,\$1]" "$1.program"
    proof_call "$1" reply_tables "$4" "$1.request"
    rm "$1.names" "$1.program" "$1.request"
}

# scalar_texts OUTPUT MODE NAMES reads named Sail helpers as an object.
scalar_texts() {
    if [ "$2" = register-source ]; then proof_call "$1" reply_tables "$2" "$3" "$base" "$model"
    else proof_call "$1" reply_tables "$2" "$3" "$base"
    fi
}

scalar_helpers() {
    names=$here/reply_tables/scalars.json
    proof_json "$names" /helpers >"$stage/helper.names"
    proof_json "$names" /registers >"$stage/register.names"
    jq -c '.registers+.generated' "$names" >"$stage/physical.names"
    scalar_texts "$stage/scalar.sail" scalar-source "$stage/helper.names"
    model_bodies "$stage/scalar.c" "$stage/helper.names" "$spans" "$model"
    scalar_texts "$stage/bank.sail" register-source "$stage/register.names"
    model_bodies "$stage/bank.c" "$stage/physical.names" "$spans" "$model"
    a32_helpers "$spans" "$model"
    a32_arithmetic "$stage/addition" "$stage/helpers.sail" "$stage/helpers.c"
    scalar_compare "$stage/part0" "$stage/scalar.sail" false scalar-helpers
    scalar_compare "$stage/part1" "$stage/scalar.c" true scalar-helpers
    scalar_compare "$stage/part2" "$stage/bank.sail" false scalar-bank
    scalar_compare "$stage/part3" "$stage/bank.c" true scalar-bank
    json "$stage/request" '[$1,$2,$3,$4,$5/0,$6,$7,$8,$9,$10]' "$stage/part0" "$stage/part1" "$stage/part2" \
        "$stage/part3" "$stage/addition" "$stage/scalar.sail" "$stage/scalar.c" "$stage/helpers.sail" \
        "$stage/helpers.c" "$stage/bank.c"
    proof_call "$stage/helpers" scalar_selection helpers "$scalar" "$stage/request" "$base"
    scalar_edits
}

# Each changed helper must fail for the reason in the plan.
scalar_edits() {
    jq -c 'with_entries(.key|="z"+.)' "$stage/bank.c" >"$stage/bank.z"
    json "$stage/request" '[$1,$2]' "$stage/scalar.sail" "$stage/bank.z"
    proof_call "$stage/edits" scalar_selection edits "$scalar" "$stage/request"
    proof_call "$stage/edit.rows" json_packets lines "$stage/edits"
    edits=0
    while read -r row; do
        printf '%s\n' "$row" >"$stage/edit"
        compiled=$(proof_json "$stage/edit" /0)
        name=$(proof_value "$stage/edit" /1)
        if [ "$compiled" = true ]; then mode=scalar-bank table=$stage/bank.c key=${name#z}
        else mode=scalar-helpers table=$stage/scalar.sail key=$name; fi
        json "$stage/part" "{\"$key\":\$1/2}" "$stage/edit"
        proof_call "$stage/table" json_packets merge "$table" "$stage/part"
        control scalar_compare "$stage/trial" "$stage/table" "$compiled" "$mode"
        [ "$accepted" = false ] || proof_die "accepted changed $name"
        same "$(cat "$work/refusal")" "$(proof_value "$stage/edit" /3)" || proof_die "wrong scalar refusal $name"
        rm -f "$stage"/trial.*
        edits=$((edits+1))
    done <"$stage/edit.rows"
}

# Run the observer against the policy build.
scalar_execution() {
    joint_verify policy "$opt_build" "$stage"
    mkdir "$work/link"
    program=$(joint_link policy "$opt_gmp" "$data/driver.c" "$stage" "$work/link") || exit 1
    feed "$data/inputs.bin" "$work/link" 120 "$program" >"$data/outputs.bin" 2>"$stage/errors" ||
        proof_die 'native trial failed'
    [ ! -s "$stage/errors" ] || proof_die 'unexpected scalar diagnostics'
    rm "$work/link/armv9.o" "$program"
}

# Evaluate the modules in Lean and let the runner compare every state.
scalar_lean() {
    proof_lean "$opt_lean_bin"
    mkdir "$work/runner"
    cp "$data/inputs.bin" "$data/outputs.bin" "$blobs/ConcreteScalarRunner.lean" "$work/runner/"
    for name in $(jq -r '.modules[]' "$scalar") ConcreteScalarRows; do
        cp "$stage/modules/$name.lean" "$work/runner/"
        scalar_command -o "$name.olean" "$name.lean" >/dev/null
    done
    scalar_command --run ConcreteScalarRunner.lean >"$data/execution.txt"
}
scalar_command() {
    if (cd "$work/runner" && ulimit -t 300 && export LEAN_NUM_THREADS=1 LEAN_PATH="$work/runner" &&
        "$lean/lean" -j1 -s131072 -DwarningAsError=true "$@") >"$stage/runner.out" 2>"$stage/runner.log" &&
        [ ! -s "$stage/runner.log" ]; then
        cat "$stage/runner.out"
        return
    fi
    echo 'scalar runner' >&2
    cat "$stage/runner.out" "$stage/runner.log" | tail -c 1500 >&2
    exit 1
}

# scalar_sample OUTPUT MODE FILE...
scalar_sample() {
    sample_output=$1
    sample_mode=$2
    shift 2
    proof_call "$sample_output" scalar_samples "$sample_mode" "$stage/parameters" "$@"
}

# Check the scalar execution projections and post-states.
scalars() {
    host_options 'packet arm effects integrated lean-bin gmp build out archive' '' \
        'packet arm effects integrated' "$@"
    for name in lean_bin gmp build; do
        eval "value=\$opt_$name"
        if [ -n "$value" ] && [ -z "$opt_out" ] || [ -z "$value" ] && [ -n "$opt_out" ]; then
            proof_die 'use --lean-bin --build and --gmp only with --out'
        fi
    done
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
    model=$stage/armv9.c
    spans=$stage/armv9.spans
    proof_call "$spans" compiler_views index "$model"
    scalar_programs
    scalar_helpers
    jq -c 'map(.[:2])' "$stage/wire" >"$stage/parameters"
    jq -c 'map(.[0])' "$stage/wire" >"$stage/names"
    proof_call "$stage/lines" json_packets lines "$stage/wire"
    proof_call "$stage/rows" json_packets rows "$stage/names" - "+$stage/lines#/2"
    proof_call "$stage/programs" json_packets object "$stage/rows"
    model_layout "$model" "$stage/abi"
    scalar_sample "$data/driver.c" driver "$here/scalar_samples/driver.c.in" "$enums" "$stage/abi" "$model"
    scalar_sample "$data/inputs.bin" inputs
    proof_call "$stage/states" scalar_eval "$stage/wire" "$enums" "$data/inputs.bin"
    size=$((272*192*$(proof_archive count "$stage/wire")))
    head -c "$size" "$stage/states" >"$stage/expected"
    tail -c "+$((size+1))" "$stage/states" >"$stage/dynamic"
    scalar_calls "$stage/programs" "$stage/static"
    json "$stage/request" '[$1,$2,$3]' "$stage/index" "$stage/dynamic" "$stage/static"
    proof_call "$stage/receipt" scalar_selection report "$scalar" "$stage/request"
    proof_json "$stage/receipt" /1 >"$stage/facts"
    mkdir "$stage/modules"
    for name in $(jq -r '.modules[]' "$scalar"); do cp "$here/$name.lean" "$stage/modules/"; done
    proof_call "$stage/modules/ConcreteScalarRows.lean" scalar_rows "$stage/wire"
    blobs=$stage/blobs
    mkdir "$blobs"
    cp "$here/ConcreteScalarRunner.lean" "$blobs/"
    if [ -n "$opt_archive" ]; then take "$opt_archive/outputs.bin" "$data/outputs.bin" 16777216
    else scalar_execution; fi
    scalar_sample "$stage/difference" difference "$stage/expected" "$data/outputs.bin"
    [ "$(proof_archive count "$stage/difference")" = 0 ] || proof_die "$(jq -r '"(\u0027\(.[0])\u0027, \(.[1]), [" +
        (.[2]|map("("+(map(tostring)|join(", "))+")")|join(", "))+"])"' "$stage/difference")"
    if [ -n "$opt_archive" ]; then take "$opt_archive/execution.txt" "$data/execution.txt" 1024
    else scalar_lean; fi
    printf '%s states matched\n' "$(proof_json "$stage/facts" /states)" >"$stage/matched"
    cmp -s "$stage/matched" "$data/execution.txt" || proof_die 'wrong Lean replay'
    scalar_mismatches
    scalar_receipt
}

# One flipped bit of the post-states must be found at its exact place.
scalar_mismatches() {
    post=$(proof_archive count "$scalar" /post)
    i=0
    while [ "$i" -lt "$post" ]; do
        proof_call "$stage/reply" scalar_selection mismatch "$scalar" "$stage/names" "$stage/expected" "$i"
        proof_split "$stage/reply" "$stage/detail" "$stage/changed"
        scalar_sample "$stage/difference" difference "$stage/expected" "$stage/changed"
        same "$(cat "$stage/difference")" "$(cat "$stage/detail")" || proof_die 'wrong scalar mismatch location'
        i=$((i+1))
        edits=$((edits+1))
    done
}

scalar_receipt() {
    printf '{"model":"%s","object":"%s","policy":"%s","signatures":"%s","graph":"%s","values":"%s","inventory":"%s"}\n' \
        "$(joint_pin policy model)" "$(joint_pin policy object)" "$(joint_pin policy report)" \
        "$(stage_pin formals/report)" "$(effect_pin graph)" "$(effect_pin values)" \
        "$(proof_value "$scalar" /inventory)" >"$stage/parents"
    printf '{"saturation":%s,"bankRoutes":%s,"mutations":%s}\n' \
        "$(proof_archive count "$stage/helpers" /0/saturate)" \
        "$(proof_archive count "$stage/helpers" /1/routes)" "$edits" >"$stage/more"
    proof_call "$stage/report" json_packets merge "$stage/facts" "$stage/parents" "$stage/more"
    json "$stage/tables" '{"targets":$1/0,"programs":$2,"helperRows":$3/0,"banks":$3/1}' "$stage/receipt" \
        "$stage/programs" "$stage/helpers"
    spread "$stage/tables" "$data"
    for file in "$stage"/modules/*.lean; do proof_place "$file" "${file##*/}"; done
    jq -r '"\(.targets) integer bodies, \(.states) post-states"' "$stage/report"
    seal_report "$(proof_value "$scalar" /report)" "$stage/report" "$scalar" 1 ''
}

# receipt OUTPUT MODE FILE... for the reader of the memory trials.
receipt() {
    receipt_output=$1
    receipt_mode=$2
    shift 2
    proof_call "$receipt_output" memory_receipt "$receipt_mode" "$memory" "$@"
}

# Compare both dispatchers for the load and store group and follow every
# MOPS opcode to its handler. Leave labels, words, effects, resume and
# choices in $stage and the setup rows of the four handlers.
memory_tables() {
    # The joint proof has loaded this parent before.
    [ -d "$parent/mops" ] || proof_pinned mops "$opt_effects/mops" "$(proof_value "$choices" /report)"
    sail=$(source_file src/instrs64.sail)
    decoder_clauses "$stage"
    decoder_unit "$stage/group" A64_LoadStore "$spans" "$model"
    decoder_unit "$stage/root" A64 "$spans" "$model"
    proof_json "$stage/dispatch" /0/A64_LoadStore >"$stage/load"
    json "$stage/request" '[$1,$2/0,$3/1/A64_LoadStore,$2/1,$3/2/A64,$4/0,$4/1]' "$stage/load" \
        "$stage/group" "$stage/dispatch" "$stage/root"
    receipt "$stage/routes" routes "$stage/request"
    jq -c '[.[].target|select(contains("mcpymset"))]|unique' "$stage/load" >"$stage/names"
    proof_call "$stage/decoders" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/reply" mops_dispatch labels "$sail" "$stage/load" "$parent/mops/sites.json" \
        "$stage/decoders"
    proof_json "$stage/reply" /0 >"$stage/labels"
    proof_json "$stage/reply" /1 >"$stage/selectors"
    proof_call "$stage/opcodes" mops_trials opcodes "$stage/selectors"
    proof_call "$stage/words" mops_dispatch paths "$stage/routes" "$stage/load" "$stage/selectors" "$stage/opcodes"
    proof_call "$stage/names" mops_dispatch names
    proof_call "$stage/helpers" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/choices" mops_dispatch choices "$(source_file src/mem.sail)" \
        "$(source_file src/stubs.sail)" "$stage/helpers" "$model"
    memory_setup
}

memory_setup() {
    proof_json "$choices" /targets >"$stage/names"
    [ "$(proof_archive count "$stage/names")" = 4 ] || proof_die 'expected four MOPS handlers'
    proof_call "$stage/handlers" joint_build bodies "$stage/names" "$spans" "$model"
    mkdir "$stage/setup"
    i=0
    for kind in cpy cpyf set setg; do
        row=$stage/setup/$i
        target=$(proof_value "$choices" "/targets/$i")
        proof_call "$row.sail" mops_dispatch function "$target" "$sail"
        proof_call "$row.source" mops_setup source "$kind" "$row.sail"
        proof_call "$row.c" json_packets text "$stage/handlers" "/$target"
        proof_call "$row.extract" mops_setup extract "$kind" "$row.c"
        proof_call "$row.evaluate" mops_setup evaluate "$kind" "$row.c"
        json "$row.first" '{"source":$1/0}' "$row.source"
        json "$row.second" '{"source":$1/1}' "$row.source"
        proof_call "$row.effect" json_packets merge "$row.extract" "$row.first"
        proof_call "$row.gate" json_packets merge "$row.evaluate" "$row.second"
        i=$((i+1))
    done
    proof_archive array "$stage"/setup/*.effect >"$stage/effects"
    proof_archive array "$stage"/setup/*.gate >"$stage/resume"
}

# memory_equations DIR renders the setup and continuation modules.
memory_equations() {
    proof_call "$1/IntegratedMemoryExtracted.lean" mops_setup setup-lean "$stage/effects" \
        "$here/mops_setup/IntegratedMemoryExtracted.lean.in"
    proof_call "$1/IntegratedMemoryGate.lean" mops_setup gate-lean "$stage/resume" \
        "$here/mops_setup/IntegratedMemoryGate.lean.in"
}

# memory_source OUTPUT MODEL TEMPLATE writes an observer for one model.
memory_source() {
    model_layout "$2" "$1.abi"
    proof_call "$1" mops_observer driver "$here/mops_observer/$3" "$1.abi" "$2"
    rm "$1.abi"
}
memory_observer() { proof_call "$1" mops_observer instrument "$here/mops_observer/access.c.in" "$2"; }

# memory_link KIND DIR links the clean and the monitored observer with the
# checked build in DIR.
memory_link() {
    folder=$work/links/$1
    mkdir -p "$folder"
    program=$(joint_link "$1" "$opt_gmp" "$data/driver.c" "$2" "$folder") || exit 1
    mv "$program" "$folder/clean"
    memory_observer "$stage/observer" "$stage/lib/rts.c"
    cmp -s "$stage/observer" "$data/observer.c" || proof_die 'observer drift'
    cp "$data/observer.c" "$folder/rts.c"
    program=$(joint_link_trial "$folder" "$opt_gmp" monitored) || exit 1
    printf '{"clean":"%s","monitored":"%s"}\n' "$(sha "$folder/clean")" "$(sha "$program")" >"$stage/linked"
    json "$stage/expected" "\$1/links/$1" "$memory"
    cmp -s "$stage/linked" "$stage/expected" || proof_die "different native link $(show "$stage/linked")"
}

# Run each planned request against its pair of links. A failed launch is
# reported only when no earlier reply differs.
memory_replies() {
    jq -r '.[]|"\(.[0]) \(.[1]) \(.[2])"' "$stage/jobs" | awk '{printf "%05d %s\n",NR-1,$0}' >"$stage/schedule"
    mkdir "$work/replies"
    xargs -n 4 -P 3 sh -c '
        cd "$1/replies" || exit 255
        tail -c "+$(($5+1))" "$2" | head -c "$(($6-$5))" >"$3.input"
        for name in monitored clean; do
            program=$1/links/$4/$name
            code=0
            cat "$3.input" | if [ "$name" = clean ]; then (ulimit -t 5; exec "$program")
            else (ulimit -t 5; exec "$program" "$3.events"); fi >"$3.$name" 2>"$3.error" || code=$?
            if [ "$code" != 0 ] || [ -s "$3.error" ]; then
                { printf "%s %s " "$name" "$code"; head -c 160 "$3.error"; echo; } >"$3.failed"
                exit 0
            fi
        done' sh "$work" "$stage/packet" <"$stage/schedule" || proof_die 'incomplete memory trials'
    count=$(($(wc -l <"$stage/schedule")))
    failure=
    for name in "$work"/replies/*.failed; do
        [ -e "$name" ] || break
        failure=$name
        count=${name##*/}
        count=$(printf '%s' "${count%.failed}" | sed 's/^0*//')
        count=${count:-0}
        break
    done
    proof_call "$stage/replies" joint_sites frames "$work/replies" "$count" clean monitored events
    memory_compare
    [ -z "$failure" ] || proof_die "$(cat "$failure")"
}

# The archived runtime controls keep the first 240 characters of the
# earlier message, so name the trial in the same form.
memory_compare() {
    proof_reader memory_receipt
    if "$reader" compare "$memory" "$stage/packet" "$stage/replies" >/dev/null 2>"$stage/refusal"; then return; fi
    message=$(sed -n 1p "$stage/refusal")
    label=$(printf '%s\n' "$message" |
        sed -nE 's/^(combined|policy) (clean state|monitored state|access) trial [0-9]+ record .*$/\2/p')
    if [ -z "$label" ]; then
        [ -z "$failure" ] || proof_die "$(cat "$failure")"
        proof_die "$(cat "$stage/refusal")"
    fi
    [ "$label" != 'monitored state' ] || proof_die 'different architectural observations'
    detail=${message#* trial }
    proof_call "$stage/message" joint_sites refusal "$stage/trials" "${label##* }" "${detail%% *}" "${detail#* }"
    proof_die "$(cat "$stage/message")"
}

# Reset-to-MOPS trials of both joint builds.
memory_run() {
    [ -z "$opt_jobs" ] || proof_die 'use --jobs only with --choices'
    for name in lean_bin gmp build policy_build; do
        eval "value=\$opt_$name"
        if [ -n "$value" ] && [ -z "$opt_out" ] || [ -z "$value" ] && [ -n "$opt_out" ]; then
            proof_die 'use --build --policy-build --gmp and --lean-bin with --out'
        fi
    done
    printf '["%s","%s","%s",["%s","%s"]]\n' "$(joint_pin combined report)" "$(joint_pin policy report)" \
        "$(proof_value "$choices" /report)" "$(joint_pin combined object)" "$(joint_pin policy object)" >"$stage/pins"
    json "$stage/parents" '[$1/combined,$1/policy,$1/previous,$1/objects]' "$memory"
    cmp -s "$stage/pins" "$stage/parents" || proof_die 'different memory parents'
    joint_refusal='wrong MOPS policy'
    joint_both
    [ "$(jq -r '.Unpredictable_MOPSOVERLAP31' "$stage/rules.json")" = Constraint_UNDEF ] ||
        proof_die 'wrong MOPS policy'
    memory_tables
    memory_source "$data/driver.c" "$model" driver.c.in
    memory_source "$stage/driver" "$stage/armv9.c" driver.c.in
    cmp -s "$data/driver.c" "$stage/driver" || proof_die 'different observation ABI'
    memory_observer "$data/observer.c" "$stage/lib/rts.c"
    proof_call "$stage/packet" mops_trials generate "$stage/selectors" "$stage/words"
    receipt "$stage/reply" prepare "$stage/packet"
    proof_split "$stage/reply" "$stage/header" "$data/IntegratedMemoryObserved.lean"
    proof_json "$stage/header" /1/trials >"$stage/trials"
    proof_json "$stage/header" /2 >"$stage/report"
    proof_json "$stage/header" /3 >"$stage/jobs"
    [ -z "$opt_out" ] || memory_native
    jq -r '.[0]|to_entries[]|"\(.key) \(.value[0]) \(.value[1])"' "$stage/header" >"$stage/ranges"
    while read -r name first last; do
        absent "$data/$name" || proof_die 'duplicate filename'
        span "$stage/packet" "$first" "$last" >"$data/$name"
    done <"$stage/ranges"
    proof_json "$stage/report" /counts >"$stage/counts"
    echo "Memory $(show "$stage/counts") distinct setup outcomes $(proof_json "$stage/report" /samples)"
    memory_equations "$data"
    for name in IntegratedMemory IntegratedMemorySetup IntegratedMemoryResume; do
        proof_place "$here/$name.lean" "$name.lean"
    done
    json "$stage/tables" '{"sites":$1,"words":$2,"effects":$3,"resume":$4,"choices":$5,"trials":$6}' \
        "$stage/labels" "$stage/words" "$stage/effects" "$stage/resume" "$stage/choices" "$stage/trials"
    spread "$stage/tables" "$data"
    json "$stage/plan" '{"imports":$1/imports,"negative":$1/controls}' "$memory"
    seal_report "$(proof_value "$memory" /report)" "$stage/report" "$stage/plan" 1 ''
}

# The policy stage also leaves the joint source without the policy edit.
joint_both() {
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
    model=$stage/joint.c
    spans=$stage/joint.spans
}

# Each build has its own source next to the same runtime library.
memory_native() {
    for kind in combined policy; do
        mkdir "$stage/$kind"
        cp -R "$stage/lib" "$stage/runtime" "$stage/$kind/"
    done
    cp "$model" "$stage/combined/armv9.c"
    cp "$stage/armv9.c" "$stage/policy/armv9.c"
    joint_load combined "$opt_build" "$stage/combined" 'combined input drift'
    joint_verify policy "$opt_policy_build" "$stage/policy"
    memory_link combined "$stage/combined"
    memory_link policy "$stage/policy"
    memory_replies
}

memory_options() {
    most_jobs=5
    host_options 'packet arm effects choices build policy-build gmp lean-bin jobs out archive' '' \
        'packet arm' "$@"
    [ -z "$opt_effects" ] || [ -z "$opt_choices" ] ||
        misuse 'argument --choices: not allowed with argument --effects'
    [ -n "$opt_effects$opt_choices" ] || misuse 'one of the arguments --effects --choices is required'
    if [ -n "$opt_choices" ]; then choices_run; else memory_run; fi
}

# generated MODEL DIR reads every generated decoder with its scratch region.
# DIR/tables is [tables, misses, routes, number of checked tags].
generated() {
    mkdir -p "$2/regions"
    proof_call "$2/native" dispatch_decode model "$1"
    jq -c '[to_entries[]|["z__Decode"+.key,.value[1],.value[0][3]]]' "$2/native" >"$2/request"
    proof_call "$2/spans" helper_bindings regions "$2/request" "$1"
    jq -c '[.[][2]]' "$2/native" >"$2/bounds"
    same "$(proof_archive compact "$2/spans")" "$(proof_archive compact "$2/bounds")" ||
        proof_die 'different scratch region'
    jq -c 'def named(f): with_entries(select(f)|.value|=.[0]); [
        (named(.value[0][1]!=null)|map_values(.[0])),(named(.value[0][1]!=null)|map_values(.[1])),
        (named(.value[0][1]==null)|map_values(.[0])),([.[][0]|select(.[1]!=null)|.[2][]]|unique|length)]' \
        "$2/native" >"$2/tables"
    jq -c '[.[][0]|select(.[1]!=null)|.[2][]]|unique' "$2/native" >"$2/tags"
    jq -r 'to_entries[]|"\(.key) \(.value[2][0]) \(.value[2][1])"' "$2/native" >"$2/groups"
    while read -r name first last; do
        span "$1" "$first" "$last" >"$2/regions/$name"
    done <"$2/groups"
}

# The policy build and one other permitted choice for overlapping loads.
choices_run() {
    for name in lean_bin gmp policy_build; do
        eval "value=\$opt_$name"
        if [ -n "$value" ] && [ -z "$opt_out" ] || [ -z "$value" ] && [ -n "$opt_out" ]; then opt_build=mixed; fi
    done
    [ -z "$opt_build" ] || proof_die 'use --policy-build, --gmp and --lean-bin only for a fresh run'
    printf '["%s","%s","%s","%s"]\n' "$(joint_pin policy model)" "$(joint_pin policy object)" \
        "$(stage_pin policy/report)" "$(joint_pin policy constraints)" >"$stage/pins"
    json "$stage/pinned" '[$1,$2/runtime]' "$stage/pins" "$(joint_profile policy)"
    json "$stage/parents" '[[$1/constrained,$1/objects/1,$1/inner,$1/constraints],$1/runtime]' "$memory"
    cmp -s "$stage/pinned" "$stage/parents" || proof_die 'different choice parents'
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
    choice_modules
    choice_artifacts
    pin=$(proof_value "$memory" /choice)
    if [ -n "$opt_archive" ]; then
        proof_archive read "$opt_archive/report.json" 1048576 "$pin" >"$stage/recorded" || exit 1
        proof_logs "$stage/recorded" "$stage/modules" "$work/logs"
        proof_json "$stage/recorded" /executables >"$stage/links"
    else
        proof_lean "$opt_lean_bin"
        proof_replay "$stage/modules" "$work/proof" "${opt_jobs:-3}"
        proof_json "$stage/facts" /negative >"$stage/negative"
        proof_reject "$work/proof" "$(proof_value "$here/overlap_choices/claims.json" /imports)" "$stage/negative"
        mv "$work/proof/logs" "$work/logs"
        choice_links
    fi
    proof_validate "$stage/modules" "$work/logs"
    proof_archive modules "$work/logs" .log >"$stage/logs"
    json "$stage/request" "[\$1,$audited,\$2,\$3,{\"choices.patch\":#4,\"trial.c\":#5,\"observations.json\":#6,
        \"SemanticsChoices.lean\":#7}]" "$stage/facts" "$stage/logs" "$stage/links" "$data/choices.patch" \
        "$data/trial.c" "$data/observations.json" "$data/SemanticsChoices.lean"
    receipt "$stage/receipt" seal "$stage/request"
    proof_archive compact "$stage/receipt" >"$data/report.json"
    deliver "$pin"
    if [ -n "$opt_archive" ]; then
        echo 'Authenticated policy choice proof and 10 reset trials. No Lean or native execution.'
    else echo 'Replayed 80 modules, 9 controls and 10 reset trials.'
    fi
}

# Neither edit may change the decoders. Collect the modules that the choice
# proof imports.
choice_modules() {
    proof_call "$stage/reply" overlap_choices edit "$stage/rules.json" "$stage/armv9.c"
    proof_split "$stage/reply" "$stage/edit" "$stage/variant.c"
    same "$(sha "$stage/variant.c")" "$(proof_value "$memory" /variant)" || proof_die 'policy edit drift'
    proof_pinned constraints "$opt_choices/constraints" "$(joint_pin policy constraints)"
    proof_pinned lookup "$opt_choices/lookup" "$(stage_pin policy/report)"
    decoder_clauses "$stage"
    generated "$stage/armv9.c" "$stage/first"
    proof_call "$stage/compared" dispatch_tables compare "$stage/dispatch" "$stage/first/tables"
    generated "$stage/variant.c" "$stage/second"
    for name in tables tags; do
        cmp -s "$stage/first/$name" "$stage/second/$name" || proof_die 'unexpected dispatch edit'
    done
    diff -r "$stage/first/regions" "$stage/second/regions" >/dev/null || proof_die 'unexpected dispatch edit'
    proof_json "$stage/dispatch" /0/A64_LoadStore >"$stage/load"
    json "$stage/request" '[$1,$2,$3,$4]' "$parent/constraints/keys.json" "$parent/constraints/values.json" \
        "$parent/constraints/guards.json" "$stage/load"
    proof_call "$stage/uses" overlap_choices bind "$stage/request" "$parent/lookup/InnerJoinRows.lean" \
        "$parent/lookup/PathRows.lean"
    mkdir "$stage/candidates" "$stage/modules"
    cp "$parent"/constraints/*.lean "$parent"/lookup/*.lean "$stage/candidates/"
    proof_call "$stage/decoders" dispatch_tables modules "$stage/dispatch" "$stage/first/tables"
    mkdir "$stage/texts"
    proof_call "$stage/names" json_packets keys "$stage/decoders"
    proof_call "$stage/list" json_packets texts "$stage/decoders" "$stage/texts"
    set -- "$stage"/texts/*
    for name in $(jq -r '.[]' "$stage/names"); do
        cp "$1" "$stage/candidates/$name.lean"
        shift
    done
    for name in Dispatch SailFields SemanticsChoices; do cp "$here/$name.lean" "$stage/candidates/"; done
    proof_archive modules "$stage/candidates" >"$stage/sources"
    proof_call "$stage/closure" dispatch_tables closure SemanticsChoices "$stage/sources"
    for name in $(jq -r '.[]' "$stage/closure"); do
        cp "$stage/candidates/$name.lean" "$stage/modules/" || proof_die 'invalid dispatch modules'
    done
}

choice_artifacts() {
    memory_source "$data/trial.c" "$stage/armv9.c" choices.c.in
    memory_source "$stage/driver" "$stage/variant.c" choices.c.in
    cmp -s "$data/trial.c" "$stage/driver" || proof_die 'driver ABI differs'
    printf '[%s]' "$(cat "$stage/edit")" >"$stage/patch"
    proof_call "$data/choices.patch" json_packets text "$stage/patch" /0
    proof_call "$stage/samples" overlap_choices samples
    proof_archive compact "$stage/samples" >"$data/observations.json"
    proof_place "$stage/modules/SemanticsChoices.lean" SemanticsChoices.lean
    set --
    list=
    for file in "$stage"/modules/*.lean; do
        name=${file##*/}
        list="$list,\"${name%.lean}\":\"$(sha "$file")\""
    done
    printf '{%s}\n' "${list#,}" >"$stage/digests"
    receipt "$stage/facts" choice "$here/overlap_choices/claims.json" "$stage/uses" "$stage/digests"
}

# Compile the other choice and reset both programs with every case.
choice_links() {
    joint_verify policy "$opt_policy_build" "$stage"
    mkdir "$stage/variant"
    cp "$stage/variant.c" "$stage/variant/armv9.c"
    cp "$stage"/lib/*.h "$stage/variant/"
    include=$(CDPATH='' cd -- "$opt_gmp" && pwd -P)/include
    (cd "$stage/variant" && /usr/bin/clang -I "$include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) ||
        proof_die 'model compilation failed'
    take "$stage/variant/armv9.o" "$stage/alternate.o" 134217728 "$(proof_value "$memory" /alternate_object)"
    choice_native policy "$stage/armv9.o"
    choice_native alternate "$stage/alternate.o"
    printf '{"policy":"%s","alternate":"%s"}\n' "$(cat "$stage/policy.sha")" "$(cat "$stage/alternate.sha")" \
        >"$stage/links"
}

# choice_native NAME OBJECT
choice_native() {
    folder=$work/links/$1
    mkdir -p "$folder/replies"
    cp "$stage"/lib/* "$folder/"
    cp "$data/trial.c" "$folder/"
    cp "$2" "$folder/armv9.o"
    program=$(joint_link_trial "$folder" "$opt_gmp" trial) || exit 1
    json "$stage/request" "\$1/$1" "$data/observations.json"
    proof_call "$stage/words" overlap_choices trials "$stage/request"
    count=0
    for word in $(jq -r 'keys_unsorted[]' "$stage/words"); do
        reply=$folder/replies/$(printf %05d "$count")
        (cd "$folder" && ulimit -t 30 && exec "$program" "$word") >"$reply.out" 2>"$reply.error" ||
            proof_die 'native trial failed'
        count=$((count+1))
    done
    proof_call "$stage/replies" joint_sites frames "$folder/replies" "$count" out error
    receipt "$stage/accepted" resets "$stage/words" "$stage/replies"
    sha "$program" >"$stage/$1.sha"
}

# Project the four MOPS handlers on both sides and transpose their loops.
projections() {
    trace_words
    [ "$(jq -c '[(.names|length),(.writes|length)]' "$stage/words")" = '[460,48]' ] || proof_die 'event dictionary'
    effect_declarations "$stage"
    proof_json "$choices" /targets >"$stage/targets"
    proof_call "$stage/rows" json_packets rows "$stage/targets" - "$stage/declarations.json#/4"
    proof_call "$stage/sail.json" json_packets object "$stage/rows"
    proof_call "$stage/c.json" joint_build bodies "$stage/targets" "$spans" "$model"
    trace_bodies sail "$stage/targets" "$stage/sail.json" "$stage/sail.traces"
    trace_bodies c "$stage/targets" "$stage/c.json" "$stage/c.traces"
    mkdir "$stage/loops"
    i=0
    for target in $(jq -r '.[]' "$stage/targets"); do
        loop=$stage/loops/$i
        proof_json "$parent/values/targets.json" "/$target" >"$loop.program"
        for language in sail c; do
            proof_json "$stage/$language.traces" "/$target" >"$loop.$language"
            cmp -s "$loop.$language" "$loop.program" || proof_die "different terms in $target"
            proof_call "$loop.bound" choice_trials bind "$i" "$loop.$language"
            proof_call "$loop.$language.rows" mops_loops rows "$i" "$loop.$language"
        done
        cmp -s "$loop.sail.rows" "$loop.c.rows" || proof_die 'different loop transition'
        proof_call "$loop.controls" mops_loops controls "$i" "$loop.program"
        proof_call "$loop.source" json_packets text "$stage/sail.json" "/$target"
        proof_call "$loop.text" json_packets text "$stage/c.json" "/$target"
        json "$loop.pin" '{"sail":#1,"c":#2}' "$loop.source" "$loop.text"
        i=$((i+1))
    done
    joined "$stage/arms" "$stage"/loops/*.sail.rows
    joined "$stage/controls" "$stage"/loops/*.controls
    proof_archive array "$stage"/loops/*.pin >"$stage/pin.list"
    proof_call "$stage/pin.lines" json_packets lines "$stage/pin.list"
    effect_named "$stage/targets" "$stage/pin.lines" "$stage/pins"
    proof_call "$stage/rows" json_packets rows "$stage/targets" - "$parent/values/targets.json"
    proof_call "$stage/programs" json_packets object "$stage/rows"
}

# joined OUTPUT FILE... writes the elements of several arrays as one.
joined() {
    joined_output=$1
    shift
    for file do proof_call "$joined_output.lines" json_packets lines "$file"; cat "$joined_output.lines"; done \
        >"$joined_output.all"
    { printf '['; tr '\n' , <"$joined_output.all" | sed 's/,$//'; printf ']\n'; } >"$joined_output"
}

# Compare the shift, choice and tag sites of the repaired model with the
# parents that proved each repair.
candidates() {
    joint_refusal='different constraint profile'
    joint_both
    proof_pinned mops "$opt_effects/mops" "$(proof_value "$choices" /report)"
    proof_pinned a32 "$opt_effects/a32" "$(proof_value "$bindings" /report)"
    if ! cmp -s "$parent/mops/choices.patch" "$stage/choices.patch" ||
        ! cmp -s "$parent/a32/arith-shiftr.patch" "$stage/arith-shiftr.patch" ||
        ! same "$(proof_value "$parent/a32/report.json" /model)" "$(stage_pin formals/model)"; then
        proof_die 'wrong repairs'
    fi
    proof_call "$stage/valid" a32_runtime validate "$stage/lib/sail.c"
    [ "$(cat "$stage/valid")" = ok ] || proof_die 'different repaired helper'
    proof_call "$stage/shifts" joint_sites arithmetic "$stage/lib/sail.c" "$model" "$spans"
    for name in CPYSizeChoice SETSizeChoice; do
        proof_call "$stage/$name" mops_dispatch function "z$name" "$(source_file src/stubs.sail)"
    done
    jq -c '.choices+["zAArch64_AllocationTagFromAddress"]' "$choices" >"$stage/names"
    proof_call "$stage/bodies" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/valid" joint_sites stubs "$stage/bodies" "$(source_file src/v8_base.sail)" \
        "$stage/CPYSizeChoice" "$stage/SETSizeChoice"
    proof_call "$stage/names" json_packets keys "$choices" /alignment
    proof_call "$stage/bodies" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/alignment" choice_trials alignment "$choices" "$stage/bodies"
    a32_helpers "$spans" "$model"
    a32_shifts "$stage/wires" "$stage/helpers.sail" "$stage/helpers.c"
    proof_archive compact "$stage/wires" >"$stage/wires.json"
    cmp -s "$stage/wires.json" "$parent/a32/wires.json" || proof_die 'different shift selectors'
    memory_tables
    projections
    proof_call "$stage/policy.spans" compiler_views index "$stage/armv9.c"
    proof_call "$stage/valid" joint_sites outside "$(proof_value "$(joint_profile policy)" /call)" \
        "$model" "$spans" "$stage/armv9.c" "$stage/policy.spans"
}

# The joint proof of both builds.
joint() {
    host_options 'packet arm effects lean-bin jobs out archive' '' 'packet arm effects' "$@"
    plan=$here/joint_sites/proof.json
    candidates
    memory_equations "$data"
    proof_call "$data/IntegratedRows.lean" mops_loops lean "$stage/arms" "$here/mops_loops/IntegratedRows.lean.in"
    proof_call "$data/IntegratedBank.lean" wire_tables bind "$stage/wires" \
        "$here/wire_tables/IntegratedBank.lean.in" "$parent/a32/EffectA32Rows.lean"
    for name in $(jq -r '.modules[]' "$plan"); do
        absent "$data/$name.lean" || proof_die 'duplicate module'
        proof_place "$here/$name.lean" "$name.lean"
    done
    amounts=$(proof_archive count "$stage/wires" /0/2)
    joint_facts >"$stage/report"
    echo "Models $(proof_json "$stage/report" /targets) arms $(proof_json "$stage/report" /arms)" \
        "negative edits $(proof_json "$stage/report" /mutations)"
    json "$stage/tables" '{"targets":$1,"steps":$2,"controls":$3,"shifts":$4,"pins":$5,"alignment":$6,
        "setup":$7,"resume":$8}' "$stage/programs" "$stage/arms" "$stage/controls" "$stage/shifts" \
        "$stage/pins" "$stage/alignment" "$stage/effects" "$stage/resume"
    spread "$stage/tables" "$data"
    seal_report "$(proof_value "$plan" /report)" "$stage/report" "$plan" "${opt_jobs:-1}" ''
}
joint_facts() {
    printf '{"build":"%s","model":"%s","object":"%s","runtime":"%s",' "$(joint_pin combined report)" \
        "$(joint_pin combined model)" "$(joint_pin combined object)" "$(joint_pin policy runtime/sail.c)"
    printf '"policy":"%s","policyModel":"%s","policyObject":"%s","a32":"%s",' "$(joint_pin policy report)" \
        "$(joint_pin policy model)" "$(joint_pin policy object)" "$(proof_value "$bindings" /report)"
    printf '"graph":"%s","values":"%s","mops":"%s","signatures":"%s",' "$(effect_pin graph)" \
        "$(effect_pin values)" "$(proof_value "$choices" /report)" "$(stage_pin formals/report)"
    printf '"targets":%s,"loops":8,"tagLoops":2,"arms":%s,"asrSites":%s,"asrAmounts":%s,"selectors":%s,"mutations":%s}\n' \
        "$(proof_archive count "$stage/programs")" "$(proof_archive count "$stage/arms")" \
        "$(proof_archive count "$stage/shifts")" "$amounts" "$((33*amounts))" \
        "$(proof_archive count "$stage/controls")"
}

case ${1:-} in
--run-memory) shift; memory_options "$@" ;;
--run-scalars) shift; scalars "$@" ;;
--run-a32) shift; a32 "$@" ;;
*) joint "$@" ;;
esac
finished=yes
