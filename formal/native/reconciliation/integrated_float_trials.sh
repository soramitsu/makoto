#!/bin/sh
# Compare reset-to-conversion and AdvSIMD programs on both joint Arm builds
# with independently predicted machine states, and check the proofs of the
# conversions. The readers named below own every form, state and comparison.
# This script passes their documents on, runs Clang, the linked observers
# and Lean and compares the archive.
set -eu
# Bash ignores a failure inside $( ) unless it follows POSIX.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: integrated_float_trials.sh --packet DIR --arm DIR [BUILDS] OUTPUT'
    echo '       integrated_float_trials.sh --run-vectors --packet DIR --arm DIR'
    echo '                                  [--vector DIR [--bits DIR] | BUILDS] OUTPUT'
    echo '       integrated_float_trials.sh --run-fixed --packet DIR --arm DIR --concrete DIR [BUILDS] OUTPUT'
    echo '       integrated_float_trials.sh --run-decoder --packet DIR --arm DIR --effects DIR [--gmp DIR] OUTPUT'
    echo 'BUILDS is --build DIR --policy-build DIR --gmp DIR, which --out requires.'
    echo 'OUTPUT is --archive DIR, or --out DIR --lean-bin DIR.'
}
# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
# shellcheck source=float_traces.sh
. "$here/float_traces.sh"
host_plans=float_plans
stage=$work/stage
data=$work/data
mkdir "$stage"

scalar_receipt() {
    proof_call "$stage/checked" float_trials binary16 "$stage/table" "$data/answers.bin"
    proof_call "$stage/disabled" trial_traces find "$stage/programs" disabled
    mkdir "$stage/control"
    predicted "$(cat "$stage/disabled")" 1 "$stage/control"
    proof_call "$stage/slots" trial_traces controls "$plan" "$stage/control/000001.in" "$stage/control/000001.want"
    recorded_oracles "$stage/oracles"
    proof_value "$stage/head" /4
    echo
    builds_json "$stage/builds"
    json "$stage/report" '{"combined":$1/combined,"policy":$1/policy,"objects":$1/objects,"decoder_body":$2/body,
        "links":$3/links,"counts":$4/1,"legal":$4/2,"binary16_check":$5,"rejected_slots":$6,
        "oracle":$7/integrated_float_reference}' \
        "$stage/builds" "$decoder" "$plan" "$stage/head" "$stage/checked" "$stage/slots" "$stage/oracles"
    json "$stage/tables" '{"forms":$1,"traces":$2/3}' "$stage/forms" "$stage/head"
    spread "$stage/tables" "$data"
    module=$(proof_value "$plan" /module)
    proof_place "$here/$module.lean" "$module.lean"
    seal_report "$(proof_value "$plan" /report)" "$stage/report" "$plan" 1 ''
}

scalars() {
    host_options 'packet arm build policy-build gmp lean-bin out archive' '' 'packet arm' "$@"
    fresh_options
    float_models
    paired_links
    float_forms
    collect_floats
    scalar_receipt
}

fresh_options() {
    [ -n "$opt_lean_bin" ] && lean_given=1 || lean_given=
    [ -n "$opt_out" ] && out_given=1 || out_given=
    [ "$lean_given" = "$out_given" ] || proof_die 'use --lean-bin with --out'
    for given in "$opt_build" "$opt_policy_build" "$opt_lean_bin" "$opt_gmp"; do
        if [ -n "$given" ]; then given=1; fi
        [ "$given" = "$out_given" ] || proof_die 'use --build --policy-build --lean-bin --gmp with --out'
    done
}

# The instruction results of this processor, or the recorded ones.
hardware() {
    proof_call "$stage/reply" simd_trials observer "$stage/opcodes" "$here/simd_trials/observer.s.in" \
        "$here/simd_trials/observer.c.in"
    # A zero byte separates the assembly from the C source.
    size=$(LC_ALL=C tr '\n\000' ' \n' <"$stage/reply" | head -n 1 | wc -c)
    head -c "$((size-1))" "$stage/reply" >"$data/cases.s"
    tail -c "+$((size+1))" "$stage/reply" >"$data/hardware.c"
    proof_call "$stage/seeds" simd_trials seeds
    if [ -n "$opt_archive" ]; then
        take "$opt_archive/hardware.bin" "$data/hardware.bin" 2097152 "$(pin_text "$vectors" data)"
        return
    fi
    mkdir "$stage/host"
    cp "$data/hardware.c" "$stage/host/native.c"
    cp "$data/cases.s" "$stage/host/cases.s"
    (cd "$stage/host" && /usr/bin/clang -O0 -Wl,-reproducible native.c cases.s -o native) >&2 ||
        proof_die 'hardware observer compilation failed'
    status=0
    feed "$stage/seeds" "$stage/host" 120 ./native >"$data/hardware.bin" 2>"$stage/errors" || status=$?
    if [ "$status" != 0 ] || [ -s "$stage/errors" ]; then
        [ "$status" -le 128 ] || status=$((128-status))
        proof_call "$stage/reason" trial_traces failure 'hardware comparison' "$status" 200 "$stage/errors"
        cat "$stage/reason" >&2
        exit 1
    fi
    same "$(sha "$stage/host/native")" "$(pin_text "$vectors" host)" || proof_die 'wrong hardware observer'
}

vector_receipt() {
    vector_roles "$stage/roles" "$spans" "$combined"
    hardware
    compare_host
    printf 'Coverage '
    show "$stage/covered"
    collect_vectors
    json "$stage/report" '$1/0' "$stage/facts"
    printf 'Totals per build '
    proof_json "$stage/facts" /0/total >"$stage/total"
    show "$stage/total"
    json "$stage/tables" '{"targets":$1/0,"bindings":$2,"selectors":$3,"arithmetic":$4,"forms":$5,"traces":$6/1}' \
        "$stage/coverage" "$stage/bindings" "$stage/selectors" "$stage/roles" "$stage/forms" "$stage/facts"
    spread "$stage/tables" "$data"
    module=$(pin_text "$vectors" module)
    proof_place "$here/$module.lean" "$module.lean"
    seal_report "$(pin_text "$vectors" report)" "$stage/report" "$vectors" 1 ''
}

# The Makoto plan owns all pins, source names, templates and controls.
vector_proof() {
    phase=elements
    checker=packed-proof
    if [ -n "$opt_bits" ]; then
        phase=decoders
        checker=decoder-proof
    fi
    proof_call "$stage/plan" vector_elements plan "$phase"
    names=$(listed '.modules[]' "$stage/plan")
    set --
    for name in $names; do set -- "$@" "$here/$name.lean"; done
    texts_json "$stage/files" "$@"
    members='"bindings":$1,"tags":$2,"forms":$3,"rejected":$4,"policy":#5,"files":$6'
    set -- "$stage/bindings" "$stage/tags" "$stage/forms" "$stage/rejected" "$policy" "$stage/files"
    parents=$(listed '.parents|keys[]' "$stage/plan")
    for key in $parents; do
        case $key in vector) archive=$opt_vector ;; bits) archive=$opt_bits ;; *) proof_die 'unknown vector parent' ;; esac
        proof_pinned "$key" "$archive" "$(proof_value "$stage/plan" "/parents/$key")"
        names=$(listed --arg key "$key" '.read[$key][]' "$stage/plan")
        parent_texts "$stage/parent.$key" "$parent/$key"
        set -- "$@" "$stage/parent.$key"
        members="$members,\"$key\":\$$#"
    done
    policy_spans
    if [ "$(proof_json "$stage/plan" /loops)" = true ]; then
        vector_roles "$stage/roles" "$spans" "$combined"
        vector_roles "$stage/roles.policy" "$stage/policy.spans" "$policy"
        set -- "$@" "$stage/roles" "$stage/roles.policy"
        members="$members,\"roles\":\$$(($#-1)),\"policy_roles\":\$$#"
    fi
    json "$stage/metadata" "{$members}" "$@"
    jq -c --slurpfile sites "$stage/bindings" '.targets as $t|.functions+[$sites[0][]|
        select(.execute as $e|$t|index($e))|.inner]' "$stage/plan" >"$stage/wanted"
    definitions "$stage/first" "$stage/wanted" "$spans" "$combined"
    definitions "$stage/second" "$stage/wanted" "$stage/policy.spans" "$policy"
    set -- "$stage/metadata" "$stage/first" "$stage/second" "$stage/lib/sail.c"
    names=$(listed '.templates[]' "$stage/plan")
    for name in $names; do set -- "$@" "$here/vector_elements/$name"; done
    names=$(listed '.sources[]' "$stage/plan")
    for name in $names; do set -- "$@" "$(source_file "src/$name")"; done
    proof_call "$stage/result" vector_elements "$checker" "$@"
    proof_json "$stage/result" /files >"$stage/modules.json"
    names=$(listed 'keys[]' "$stage/modules.json")
    for name in $names; do
        proof_call "$data/$name.lean" json_packets text "$stage/modules.json" "/$name"
    done
    proof_json "$stage/result" /tables >"$stage/tables"
    spread "$stage/tables" "$data"
    proof_json "$stage/plan" /report >"$stage/report"
    seal_report "$(proof_value "$stage/plan" /pin)" "$stage/report" "$stage/plan" 1 ''
}

vector_trials() {
    host_options 'packet arm build policy-build gmp lean-bin vector bits out archive' '' 'packet arm' "$@"
    [ -z "$opt_bits" ] || [ -n "$opt_vector" ] || misuse '--bits requires --vector'
    if [ -n "$opt_vector" ]; then
        [ -z "$opt_build$opt_policy_build$opt_gmp" ] || misuse '--vector uses the existing model inputs'
        if { [ -n "$opt_out" ] && [ -z "$opt_lean_bin" ]; } || { [ -z "$opt_out" ] && [ -n "$opt_lean_bin" ]; }; then
            proof_die 'use --lean-bin with --out'
        fi
    else fresh_options
    fi
    float_models
    vector_selection
    if [ -n "$opt_vector" ]; then
        vector_proof
        return
    fi
    paired_links
    vector_receipt
}

fixed_trials() {
    host_options 'packet arm build policy-build gmp lean-bin concrete out archive' '' 'packet arm concrete' "$@"
    fresh_options
    float_models
    policy_spans
    paired_links
    fixed_parents
    fixed_references "$stage/callers" "$spans" "$combined"
    proof_call "$stage/wanted" vector_fixed functions
    definitions "$stage/first" "$stage/wanted" "$spans" "$combined"
    definitions "$stage/second" "$stage/wanted" "$stage/policy.spans" "$policy"
    set -- "$stage/first" "$stage/second" "$stage/lib/sail.c"
    names=$(listed '.source[]' "$fixed")
    for name in $names; do set -- "$@" "$(source_file "src/$name.sail")"; done
    proof_call "$stage/primitives" vector_fixed bind "$@"
    fixed_references "$stage/changed" "$stage/policy.spans" "$policy"
    cmp -s "$stage/callers" "$stage/changed" || proof_die 'policy changed caller'
    json "$stage/forms" '$1/0' "$stage/callers"
    collect_fixed
    proof_json "$stage/facts" /2 >"$stage/totals"
    sites=$(archive_answer count "$stage/callers" /1)
    forms=$(archive_answer count "$stage/forms")
    echo "FPToFixed $sites sites $forms forms per build $(show "$stage/totals")"
    recorded_oracles "$stage/oracles"
    printf '[%s,%s,%s]\n' "$sites" "$forms" "$(archive_answer count "$stage/primitives" /controls)" >"$stage/sizes"
    builds_json "$stage/builds"
    json "$stage/report" '{"models":[$1/combined,$1/policy],"links":$2/links,
        "parents":[$3/vector,$3/vector-bits,$3/vector-decode,$2/report],"totals":$4/2,"counts":$4/0,
        "sites":$5/0,"legal":$5/1,"mutations":$5/2,"oracle":$6/closure_vector_trials}' \
        "$stage/builds" "$plan" "$stage/pins" "$stage/facts" "$stage/sizes" "$stage/oracles"
    json "$stage/tables" '{"primitives":$1,"sites":$2/1,"traces":$3/1}' "$stage/primitives" "$stage/callers" \
        "$stage/facts"
    spread "$stage/tables" "$data"
    modules=$(listed '.modules[]' "$fixed")
    for name in $modules; do proof_place "$here/$name.lean" "$name.lean"; done
    seal_report "$(proof_value "$fixed" /report)" "$stage/report" "$fixed" 1 ''
}

# The decoders, helpers and carriers of the policy model must have the
# routes, digests and constructors that the profile and the parents name.
conversion_bindings() {
    [ "$(pin_text "$decoder" policy) $(pin_text "$decoder" execution) $(pin_text "$decoder" abi)" = \
        "$(joint_pin policy report) $(effect_pin values) $(stage_pin formals/report)" ] ||
        proof_die 'different conversion parents'
    proof_pinned values "$opt_effects/values" "$(effect_pin values)"
    json "$stage/tree" "\$1/$(pin_text "$decoder" target)" "$parent/values/targets.json"
    policy_spans
    generated_dispatch "$stage/policy.spans" "$policy"
    json "$stage/generated" '[$1/0,$2/0,$2/1,$1/1]' "$stage/routes" "$stage/clauses"
    jq -c --slurpfile plan "$decoder" 'map(.[1])+($plan[0].helpers|keys)|map("z"+gsub("z";"zz"))' \
        "$stage/masks" >"$stage/wanted"
    definitions "$stage/bodies" "$stage/wanted" "$stage/policy.spans" "$policy"
    echo '["FPConvOp","FPRounding"]' >"$stage/types"
    proof_call "$stage/reply" execution_abi enums "$stage/types" "$stage/source.sail" "$policy"
    json "$stage/enums" '[$1/FPConvOp,$1/FPRounding]' "$stage/reply"
    conversion "$stage/reply" bindings "$stage/masks" "$stage/source.sail" "$stage/rows" "$stage/generated" \
        "$stage/bodies" "$stage/enums" "$stage/tree"
}

# Compile the model whose execution function records its operands.
conversion_probe() {
    folder=$stage/probe
    mkdir "$folder"
    cp "$stage"/lib/* "$folder/"
    cp "$stage/observer.c" "$folder/armv9.c"
    cp "$here/conversion_decoder/main.c" "$folder/main.c"
    gmp=$(CDPATH='' cd -- "$opt_gmp" && pwd -P)
    sources=$(listed '.sources|join(" ")' "$here/joint_build/profile.json")
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$folder" && /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -Dmain=armv9main -w -c armv9.c &&
        /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -Wl,-reproducible armv9.o main.c $sources \
            -L "$gmp/lib" -lgmp -lz -o trial) >&2 || proof_die 'conversion probe compilation failed'
    take "$folder/trial" "$stage/program" 134217728 "$(pin_text "$decoder" executable)"
    feed "$data/inputs.bin" "$folder" 240 ./trial >"$data/observed.bin" 2>"$stage/errors" ||
        proof_die 'conversion probe failed'
    [ ! -s "$stage/errors" ] || proof_die 'unexpected observer diagnostic'
}

decoders() {
    host_options 'packet arm effects gmp lean-bin out archive' '' 'packet arm effects' "$@"
    float_models 'changed policy source'
    for name in probe.h main.h main.c; do cp "$here/conversion_decoder/$name" "$data/$name"; done
    conversion "$stage/observer.c" instrument "$policy" "$data/probe.h" "$data/main.h"
    same "$(sha "$stage/observer.c")" "$(pin_text "$decoder" probe)" || proof_die 'wrong observer model'
    conversion_masks
    conversion_bindings
    conversion "$data/inputs.bin" requests "$stage/masks"
    if [ -n "$opt_out" ]; then
        if [ -z "$opt_gmp" ] || [ -z "$opt_lean_bin" ]; then proof_die 'provide --gmp and --lean-bin'; fi
        conversion_probe
    else take "$opt_archive/observed.bin" "$data/observed.bin" 65536
    fi
    conversion "$stage/reply" observations "$stage/masks" "$data/observed.bin" \
        "$here/conversion_decoder/FloatRows.lean.in"
    proof_split "$stage/reply" "$stage/head" "$data/FloatRows.lean"
    json "$stage/report" '$1/1' "$stage/head"
    proof_json "$stage/head" /1/coverage >"$stage/coverage"
    echo "$(show "$stage/coverage") $(archive_answer count "$stage/head" /0) reached static calls"
    json "$stage/tables" '{"masks":$1,"reached":$2/0}' "$stage/masks" "$stage/head"
    spread "$stage/tables" "$data"
    proof_place "$here/IntegratedFloat.lean" IntegratedFloat.lean
    jq -c '{imports,negative:.controls}' "$decoder" >"$stage/plan"
    seal_report "$(pin_text "$decoder" report)" "$stage/report" "$stage/plan" 1 ''
}

case ${1:-} in
    --run-vectors) shift; vector_trials "$@" ;;
    --run-fixed) shift; fixed_trials "$@" ;;
    --run-decoder) shift; decoders "$@" ;;
    *) scalars "$@" ;;
esac
finished=yes
