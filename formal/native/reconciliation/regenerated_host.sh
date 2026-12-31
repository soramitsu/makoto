# Shell operations of the paired Sail projection and its Lean modules.
# Source this file after proof_host.sh and branch_host.sh. The Makoto
# readers parse the sources and own every pin inside a report.

projection_report=b416c483c5bf68ddc92130f0b8b872c1e3910c4ab6e10fb72a5a740f481e4096
projection_inventory=6e0e3584f0d4748d868a6f543e2385b25a35f5e55a5c40b07f463fb6862ea137
projection_snapshot=d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa
projection_model=ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
projection_requests=e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de

# projection_file OUTPUT FILE LIMIT [SHA256] reads one regular file.
projection_file() {
    branch_file "$1" "$2" "$3" "bad input ${2##*/}"
    if [ "$#" != 3 ]; then branch_pinned "$1" "$4" "different bytes for ${2##*/}"; fi
}

# projection_member RECORD KEY OUTPUT writes one member with sorted keys.
projection_member() {
    jq -eacS --arg k "$2" '.[$k] | if . == null then error("missing") else . end' "$1" >"$3" 2>/dev/null ||
        proof_die "missing observation $2"
}

# projection_witnesses RECORD OUTPUT
# Ask each reader for its generated Lean module. None of them reads the
# modules of another, and each refuses an observation it did not make.
projection_witnesses() {
    for key in protocol recorder callbacks address context programs profile_paths profile_guards registers; do
        projection_member "$1" "$key" "$work/tmp/w-$key"
    done
    jq -acS '[.old, .fresh, .sail.table, .generated.table]' "$1" >"$work/tmp/w-observed"
    mkdir "$work/tmp/lean"
    module() { name=$1; shift; proof_call "$work/tmp/lean/$name" "$@"; }
    proof_call "$work/tmp/fixed" recorder_checks checked "$here/step_stream.h" "$work/tmp/w-protocol"
    module RecorderReadback recorder_checks witness "$here/regenerated_run.h" "$work/tmp/w-recorder" \
        "$here/recorder_checks/RecorderReadback.lean.in"
    module EmulatorReadback emulator_readback witness "$work/tmp/w-callbacks" \
        "$here/emulator_readback/EmulatorReadback.lean.in"
    module AddressInstances translation_tables flow witness "$work/tmp/w-address"
    module ContextTables translation_tables context witness "$work/tmp/w-context"
    module BranchCode branch_programs witness "$work/tmp/w-programs"
    module BranchProfileCode profiled_branches profile "$work/tmp/w-profile_paths"
    module BranchProfileGateCode profiled_branches guard "$work/tmp/w-profile_guards"
    projection_script "$work/tmp/lean/RegisterTables" witness "$work/tmp/w-registers" "$work/tmp/w-context"
    module BranchObservations branch_readback witness "$work/tmp/w-observed"
    jq -acS . "$work/tmp/fixed" >"$2"
    for path in "$work"/tmp/lean/*; do
        jq -acS --arg k "${path##*/}" --rawfile v "$path" '.[$k] = $v' "$2" >"$work/tmp/next"
        mv "$work/tmp/next" "$2"
    done
    rm -r "$work/tmp/lean"
}

# projection_prior BUNDLE authenticates the 827 earlier modules and reads
# the operand extension.
projection_prior() {
    branch_prior "$1"
    branch_join "$work/deps" "$work/prior/full" "$work/prior/memory" "$work/prior/branch"
    projection_file "$work/tmp/program" "$1/arm64/operands/branch-operands.json" 1048576
    branch_operands "$work/tmp/program" "$work/deps" "$work/tmp/operands"
}

# projection_sources WITNESSES OUTPUT
# Join the operand extension, the generated modules and the local sources.
projection_sources() {
    jq -acSs 'add' "$work/tmp/operands" "$1" >"$work/tmp/generated"
    jq -acS 'map_values(null)' "$work/deps" >"$work/tmp/parents"
    proof_call "$2" operand_checks replay-sources "$here" "$work/tmp/generated" "$work/tmp/parents"
}

# projection_archive PACKET BUNDLE GENERATION
# Replay the independent projection, handler and branch proof inputs.
projection_archive() {
    for side in old new; do
        proof_call "$work/tmp/reply" arm_sources inspect "$side" "$1/inputs/$side/arm-v9.4-a"
    done
    arm=$1/arm64
    projection_file "$work/record" "$arm/replay/observations.json" 2097152 "$projection_report"
    projection_file "$work/inventory" "$arm/inventory.json" 16777216 "$projection_inventory"
    proof_call "$work/tmp/reply" branch_projection verify "$work/record" "$work/inventory"
    projection_witnesses "$work/record" "$work/witnesses"

    projection_file "$work/requests" "$2/arm64/observations.json" 1048576 "$projection_requests"
    projection_file "$work/tmp/r0" "$arm/handler-old.json" 2097152 \
        8e56dc7970dbac28d5b95f0b08a67bd75ea00b60f1d4ec41148ce3cdc088c267
    projection_file "$work/tmp/p0" "$arm/probe-old.json" 1048576 \
        92a63a656844c9c6e84f5c959fc28a272bf47bf12d850b0e3ec67eefba9e7ab5
    projection_file "$work/tmp/r1" "$arm/handler-new.json" 2097152 \
        6f3ab7ca30ba1cc9db7cbe7b197616924def25ee599e9e7d28c67def95c4a67e
    projection_file "$work/tmp/p1" "$arm/probe-new.json" 1048576 \
        b37ea32fffef908a587a21ede59d6c4ff95cee9a53b90d23980e00d58991b7fb
    jq -acS .bindings "$work/record" >"$work/tmp/bindings"
    jq -acSs . "$work/requests" "$work/tmp/bindings" "$work/tmp/r0" "$work/tmp/r1" "$work/tmp/p0" "$work/tmp/p1" \
        >"$work/tmp/packet"
    projection_file "$work/tmp/reserved" "$here/SailReserved.lean" 65536
    proof_call "$work/tmp/reply" sail_handlers archive "$work/tmp/packet" "$work/tmp/reserved"

    projection_prior "$2"
    projection_sources "$work/witnesses" "$work/sources"
    proof_call "$work/result" operand_checks replay-archive "$here" "$arm/replay" "$work/record" "$work/sources"
    if [ "$(jq .trusted "$work/result")" != 827 ] || [ ! -f "$arm/cold.json" ]; then
        proof_die 'expected separately replayed dependency and extension ledgers'
    fi
    projection_file "$work/cold" "$arm/cold.json" 8388608
    jq -en --slurpfile a "$work/cold" --slurpfile b "$work/deps" '($a[0] | keys) == ($b[0] | keys)' >/dev/null ||
        proof_die 'incomplete dependency ledger'
    branch_ledger "$work/cold" 'different branch dependencies'
    jq -r --slurpfile g "$3" '"Matched \($g[0].output_bytes) bytes by recorded digest, \(.prior) dependencies, " +
        "\(.extension) extension modules and \(.conclusions) conclusions."' "$work/result"
}

# projection_arm SIDE ROOT KEY OUTPUT copies one inspected Arm source.
projection_arm() {
    pin=$(jq -er --arg k "$3" '.inputs[] | select(.[0] == $k) | .[1]' "$work/$1/info") ||
        proof_die "missing Arm source $3"
    projection_file "$4" "$2/$3" 12582912 "$pin"
}

# projection_source old|new ROOT reads one Sail revision. Leave the base
# file, the helpers, their tokens and the profile digest in $work/SIDE.
projection_source() {
    mkdir "$work/$1"
    proof_call "$work/$1/info" arm_sources inspect "$1" "$2"
    projection_arm "$1" "$2" src/v8_base.sail "$work/$1/base"
    proof_call "$work/$1/inputs" branch_routes "$1" "$2/src/v8_base.sail" "$2/src/stubs.sail" "$2/src/fetch.sail"
    for i in 0 1 2; do
        jq -ej ".[$i]" "$work/$1/inputs" >"$work/tmp/text$i" || proof_die 'missing Sail source'
    done
    proof_call "$work/$1/sail" branch_routes extract sail "$work/tmp/text0" "$work/tmp/text1" "$work/tmp/text2"
    proof_call "$work/$1/words" branch_readback source "$work/$1/inputs"
    proof_call "$work/$1/profile" branch_routes profile sail "$work/tmp/text0"
}

# projection_target old|new MODEL reads the same functions of a C model.
# Leave the helpers and the tokens with their labels in $work/SIDE.
projection_target() {
    proof_call "$work/$1/selected" branch_projection select "$work/manifest" "$2"
    jq -ej .parts.Hint_Branch "$work/$1/selected" >"$work/tmp/hint" || proof_die 'missing hint function'
    jq -ej .fetch "$work/$1/selected" >"$work/tmp/fetch" || proof_die 'missing reset function'
    proof_call "$work/$1/tokens" branch_readback generated "$work/tmp/hint" "$work/tmp/fetch"
    proof_call "$work/$1/c" branch_projection target "$1" "$work/$1/selected" "$work/$1/tokens" "$2"
}

# projection_program PARTS c|sail OUTPUT pairs the two branch procedures.
projection_program() {
    echo '[]' >"$work/tmp/trees"
    for name in BranchTo BranchNotTaken; do
        jq -ej --arg k "$name" '.[$k]' "$1" >"$work/tmp/helper" || proof_die "missing helper $name"
        branch_parse "$name" "$2" "$work/tmp/helper" "$work/tmp/parsed"
        jq -acS --slurpfile p "$work/tmp/parsed" '. + $p' "$work/tmp/trees" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/tmp/trees"
    done
    proof_call "$3" branch_programs "$2" "$work/tmp/trees"
}

# projection_groups CODE REACHED OUTPUT selects the compared C functions.
projection_groups() {
    proof_call "$work/tmp/masks" sail_masks table "$1"
    proof_call "$work/tmp/tables" sail_arguments source "$1" "$work/tmp/masks"
    jq -acS --slurpfile reached "$2" --slurpfile m "$work/manifest" '
        {calls: .[1], reached: $reached[0], groups: (.[0] | keys_unsorted), profiles: ($m[0][1] | keys_unsorted),
         helpers: ["Mem_read", "Mem_read__1", "Mem_read__2", "Mem_set", "Mem_set__1", "Mem_set__2",
            "AArch64_MemSingle_read", "AArch64_MemSingle_set", "AArch64_MemSingle_read__1",
            "AArch64_MemSingle_set__1", "NewAccDesc", "CreateAccDescASIMD", "CreateAccDescGPR",
            "AlignmentEnforced", "TranslationRegime", "AArch64_UnalignedAccessFaults", "DecodeRegExtend",
            "ExtendReg", "IsAligned__1", "AllInAlignedQuantity", "ConditionHolds", "AddWithCarry", "X_read",
            "X_set", "V_read", "Vpart_read", "V_set", "CurrentVL_read", "IsSVEEnabled"]}' \
        "$work/tmp/tables" >"$work/tmp/plan"
    proof_call "$3" compiler_views targets "$work/tmp/plan"
}

# projection_recording ARCHIVE CURRENT OUTPUT
# Bind the disabled-recording summaries to the actual C definitions.
projection_recording() {
    proof_call "$work/tmp/reference" branch_routes profile c "$1"
    [ "$(LC_ALL=C grep -oF ', zBranchType_RESET, zbranch_conditional);' "$2" | wc -l | tr -d ' ')" = 2 ] ||
        proof_die 'changed reset calls'
    proof_call "$work/tmp/binding" helper_bindings qualify "$1" "$2"
    jq -e '.definitions | has("zBRBEBranch") and has("zSPEBranch") and has("zSPEBranch__1")' \
        "$work/tmp/binding" >/dev/null || proof_die 'missing recording body'
    proof_call "$work/tmp/locations" helper_bindings locations "$1" "$work/old/base" "$work/new/base"
    jq -acSn --rawfile reference "$work/tmp/reference" --slurpfile binding "$work/tmp/binding" \
        --slurpfile locations "$work/tmp/locations" \
        '{reference: $reference, binding: $binding[0], locations: $locations[0]}' >"$3"
}

# projection_profiles ARCHIVE CURRENT RECORDING OUTPUT
# Keep the generated C binding checks separate from the path projection.
projection_profiles() {
    proof_call "$work/tmp/v-old" profiled_branches old "$work/old/base"
    proof_call "$work/tmp/v-new" profiled_branches new "$work/new/base"
    proof_call "$work/tmp/v-reference" profiled_branches reference "$1"
    proof_call "$work/tmp/v-target" profiled_branches target "$2"
    [ "$(jq -r .binding.archive "$3")" = d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa ] ||
        proof_die 'wrong C reference'
    proof_call "$work/tmp/reply" helper_bindings profile "$work/tmp/v-reference" "$work/tmp/v-target"
    proof_call "$work/tmp/p-new" profiled_branches parse sail "$work/tmp/v-new"
    proof_call "$work/tmp/p-reference" profiled_branches parse c "$work/tmp/v-reference"
    proof_call "$work/tmp/p-target" profiled_branches parse c "$work/tmp/v-target"
    jq -acSn --slurpfile m "$work/manifest" --slurpfile r "$3" --slurpfile a "$work/tmp/v-old" \
        --slurpfile b "$work/tmp/p-new" --slurpfile c "$work/tmp/p-reference" --slurpfile d "$work/tmp/p-target" '
        $r[0].binding as $b0 |
        [$a[0], $b[0], $c[0], $d[0], [$m[0][0].old[0], $m[0][0].new[0], $b0.archive, $b0.current,
            ("zBRBEBranch", "zSPEBranch", "zSPEBranch__1" | $b0.definitions[.].current)]]' >"$work/tmp/views"
    proof_call "$4" profiled_branches combine "$work/tmp/views"
}

# projection_script OUTPUT MODE FILE... runs the register script with the
# readers that this run has already built.
projection_script() {
    script_output=$1
    shift
    for script_reader in compiler_views register_tables register_paths; do
        proof_reader "$script_reader"
        case $reader in /*) ;; *) reader=$PWD/$reader ;; esac
        [ -x "$work/readers/$script_reader" ] || ln -s "$reader" "$work/readers/$script_reader"
    done
    PROOF_READERS=$work/readers sh "$here/register_projection.sh" "$@" >"$script_output" || exit 1
    [ -s "$script_output" ] || proof_die 'no answer from register_projection.sh'
}

# projection_registers MODEL ROOT LIBRARY OUTPUT
projection_registers() {
    projection_arm new "$2" src/impdefs.sail "$work/tmp/impdefs"
    mkdir "$work/tmp/library"
    for name in sail.c sail_failure.c sail.h; do
        pin=$(jq -er --arg k "$name" '.inputs[$k]' "$here/register_paths/library.json") || exit 1
        projection_file "$work/tmp/library/$name" "$3/$name" 1048576 "$pin"
    done
    projection_script "$4" project "$work/new/base" "$work/tmp/impdefs" "$1" "$work/tmp/library"
}

# projection_callbacks MODEL ROOT LIBRARY OUTPUT
projection_callbacks() {
    projection_file "$work/tmp/common" "$3/concurrency_interface/common.sail" 1048576 \
        3abd5b1214933b7011623df54bea79f0f04441df384e4d909cd1b81fe0a671f8
    projection_file "$work/tmp/outcomes" "$3/concurrency_interface/translation.sail" 1048576 \
        39bb6ac26b99466406dfb26186fcd53d389aebb7fe72b3f702ef6e003e7ff658
    projection_arm new "$2" src/interface.sail "$work/tmp/interface"
    proof_call "$4" emulator_readback project "$work/tmp/common" "$work/tmp/outcomes" "$work/tmp/interface" "$1"
}

# projection_extract OLD NEW SNAPSHOT MODEL LIBRARY BUNDLE STEPS
# Read both Sail revisions and both C models. Leave the models in
# $work/snapshot and $work/current and the report in $work/record.
projection_extract() {
    mkdir "$work/snapshot" "$work/r"
    archive=$work/snapshot/armv9.c
    current=$work/current
    proof_call "$work/manifest" branch_routes manifest
    projection_source old "$1"
    projection_source new "$2"
    projection_arm new "$2" src/instrs64.sail "$work/code"
    projection_file "$work/requests" "$6/arm64/observations.json" 1048576 "$projection_requests"
    proof_call "$work/reached" sail_preflight reached "$work/code" "$work/requests"
    projection_groups "$work/code" "$work/reached" "$work/r/groups"
    branch_snapshot "$3" "$work/snapshot"
    projection_file "$current" "$4" 536870912 "$projection_model"
    projection_target old "$archive"
    projection_target new "$current"
    owner=$(jq -er .owner "$work/old/selected") || exit 1
    [ "$owner" = "$(jq -r .owner "$work/new/selected")" ] ||
        proof_die 'reset moved to another function'

    # Each Sail revision has to give the program of its own C model.
    branch_project "$work/old/sail" sail sail "$work/r/prior"
    branch_project "$work/old/c" c generated "$work/tmp/paired"
    jq -en --slurpfile a "$work/r/prior" --slurpfile b "$work/tmp/paired" \
        '$a == $b and ($a[0].hint or $a[0].reset | not)' >/dev/null || proof_die 'wrong old branch pair'
    branch_project "$work/new/sail" sail sail "$work/r/sail"
    branch_project "$work/new/c" c rebound "$work/r/generated"
    proof_call "$work/tmp/reply" branch_projection locals "$work/tmp/rows"
    jq -en --slurpfile a "$work/r/sail" --slurpfile b "$work/r/generated" \
        '$a == $b and $a[0].hint and $a[0].reset' >/dev/null || proof_die 'different current branch pair'
    projection_program "$work/new/sail" sail "$work/tmp/first"
    projection_program "$work/new/c" c "$work/tmp/second"
    jq -acs . "$work/tmp/first" "$work/tmp/second" >"$work/r/programs"
    jq -r 'map("[" + (map(length | tostring) | join(", ")) + "]") | join(", ") |
        "Read [\(.)] source and C statements."' "$work/r/programs"

    proof_call "$work/r/protocol" recorder_checks inputs "$7"
    proof_call "$work/r/recorder" recorder_checks extract "$here/regenerated_run.h" "$archive" "$current"
    jq -ac .definitions "$work/requests" >"$work/tmp/saved"
    proof_call "$work/r/bindings" branch_projection definitions "$work/reached" "$archive" "$current" "$work/tmp/saved"
    projection_recording "$archive" "$current" "$work/r/recording"
    projection_profiles "$archive" "$current" "$work/r/recording" "$work/tmp/pair"
    jq -ac '.[0]' "$work/tmp/pair" >"$work/r/profile_paths"
    jq -ac '.[1]' "$work/tmp/pair" >"$work/r/profile_guards"
    proof_call "$work/spans" compiler_views index "$current"
    projection_registers "$current" "$2" "$5" "$work/r/registers"
    projection_callbacks "$current" "$2" "$5" "$work/r/callbacks"
    proof_call "$work/r/context" translation_tables context project "$work/new/base" "$current" "$work/spans"
    proof_call "$work/r/address" translation_tables flow project "$work/old/base" "$work/new/base" "$archive" "$current"
    proof_call "$work/coverage" compiler_views selected "$work/r/groups" "$archive" "$current"
    jq -c .groups "$work/coverage" >"$work/compared"
    jq -acn --slurpfile a "$work/old/words" --slurpfile b "$work/old/tokens" '[$a[0], $b[0][0], $b[0][1]]' >"$work/r/old"
    jq -acn --slurpfile a "$work/new/words" --slurpfile b "$work/new/tokens" '[$a[0], $b[0][0], $b[0][1]]' >"$work/r/fresh"
    jq -acn --rawfile a "$work/old/profile" --rawfile b "$work/new/profile" '[$a, $b]' >"$work/r/profiles"
    pin=$(probe_digest "$archive") || exit 1
    jq -acSn --slurpfile a "$work/old/info" --slurpfile b "$work/new/info" --slurpfile c "$work/coverage" \
        --slurpfile owner "$work/new/selected" --arg first "$pin" \
        --arg second "$projection_model" --arg requests "$projection_requests" '
        {before: $a[0].revision, after: $b[0].revision, old_sha256: $first, new_sha256: $second,
         reset_owner: $owner[0].owner, observation_sha256: $requests, compared: $c[0].groups,
         definitions: $c[0].definitions}' >"$work/record"
    for path in "$work"/r/*; do
        jq -acS --arg k "${path##*/}" --slurpfile v "$path" '.[$k] = $v[0]' "$work/record" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/record"
    done
}

# projection_complete REASON compares every indexed C definition of both models.
projection_complete() {
    proof_call "$work/tmp/complete" compiler_views complete "$work/r/groups" "$work/snapshot/armv9.c" "$work/current"
    branch_canonical "$work/tmp/complete" "$work/inventory"
    proof_call "$work/tmp/reply" branch_projection verify "$work/record" "$work/inventory"
    projection_witnesses "$work/record" "$work/witnesses"
    branch_pinned "$work/inventory" "$projection_inventory" "$1"
}

# projection_handlers BUNDLE NEW MODEL SHA256 DIALECT OUTPUT
# Repeat the handler readers of handler_host.sh on one pinned model.
projection_handlers() {
    root=${2%/}
    case $root in */src) root=$(dirname "$root") ;; esac
    mkdir -p "$work/new"
    proof_call "$work/new/info" arm_sources inspect new "$root"
    projection_arm new "$root" src/instrs64.sail "$work/code"
    projection_file "$work/requests" "$1/arm64/observations.json" 1048576 "$projection_requests"
    proof_call "$work/tmp/reply" sail_preflight reached "$work/code" "$work/requests"
    projection_file "$work/model" "$3" 536870912 "$4"
    if [ ! -s "$work/proofs" ]; then
        if [ ! -s "$work/tmp/operands" ]; then projection_prior "$1"; fi
        branch_join "$work/proofs" "$work/deps" "$work/tmp/operands"
    fi
    handler_observe "$work/requests" "$work/code" "$root/src" "$work/model" "$5" "$6"
    rm "$work/model"
}

# projection_reextract PACKET BUNDLE
# Repeat the Sail and C readers using only the input files of the packet.
projection_reextract() {
    packet=$1 bundle=$2 releases=$1/inputs/releases
    first=$packet/inputs/old/arm-v9.4-a second=$packet/inputs/new/arm-v9.4-a
    # The two scripts take their readers from the environment.
    proof_reader sail_preflight
    SAIL_PREFLIGHT=${SAIL_PREFLIGHT:-$reader}
    proof_reader arm_sources
    ARM_SOURCES=${ARM_SOURCES:-$reader}
    proof_reader sail_library
    SAIL_LIBRARY=${SAIL_LIBRARY:-$reader}
    export SAIL_PREFLIGHT ARM_SOURCES SAIL_LIBRARY
    sh "$here/sail_preflight.sh" --old "$first" --new "$second" --sail-0171 "$releases/sail-0.17.1.tbz" \
        --sail-019 "$releases/sail-0.19.tbz" --bundle "$bundle" >"$work/preflight" || proof_die 'invalid Sail preflight'
    projection_file "$work/tmp/prior" "$bundle/arm64/preflight/sail-preflight.json" 2097152 \
        953c376f131162e16864d56aae0316243eacc91b681ce9af9d9d9bcee56ba8de
    cmp -s "$work/preflight" "$work/tmp/prior" || proof_die 'different preflight'
    [ ! -L "$releases/sail-0.19.tbz" ] || proof_die 'linked Sail archive'
    sh "$here/sail_library/stage.sh" "$releases/sail-0.19.tbz" "$work/library" >"$work/staged" ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    projection_file "$work/tmp/build" "$packet/toolchain/inputs.json" 1048576 \
        d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f
    jq -en --slurpfile a "$work/staged" --slurpfile b "$work/tmp/build" '$a[0] == $b[0].release' >/dev/null ||
        proof_die 'different release library'
    projection_extract "$first" "$second" "$second/snapshots/c/armv9.c.gz" "$packet/toolchain/arm-v9.4-a/armv9.c" \
        "$work/library" "$bundle" "$packet/arm64/replay"
    projection_file "$work/tmp/prior" "$packet/arm64/replay/observations.json" 2097152 "$projection_report"
    cmp -s "$work/record" "$work/tmp/prior" || proof_die 'changed paired projections'
    projection_complete 'changed C definition inventory'
    : >"$work/cells"
    projection_handlers "$bundle" "$second" "$work/snapshot/armv9.c" "$projection_snapshot" 0 "$work/handlers"
    branch_pinned "$work/handlers" 8e56dc7970dbac28d5b95f0b08a67bd75ea00b60f1d4ec41148ce3cdc088c267 \
        'changed handler extraction'
    projection_handlers "$bundle" "$second" "$work/current" "$projection_model" 1 "$work/handlers"
    branch_pinned "$work/handlers" 6f3ab7ca30ba1cc9db7cbe7b197616924def25ee599e9e7d28c67def95c4a67e \
        'changed handler extraction'
    echo 'Reconstructed the Sail and C projections, inventory and both handler reports.'
}
