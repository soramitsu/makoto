# Native trials of the generated C. operand_proofs.sh sources this file.
# The recorded executable and output come from the Arm object of the packet.
boot=$here/operand_stages/boot.json

# model_interface OUTPUT declares the layouts and state of the C model.
model_interface() {
    arm_model
    rows "$1" interface "$arm/model.c" "$boot"
}

# trial_runtime DIRECTORY copies the pinned runtime files.
trial_runtime() {
    library
    rows "$tmp/runtime.names" one '["$!each",["$!entries","$b/runtime"],["$!join"," ","$"]]' b "$boot"
    proof_archive lines "$tmp/runtime.names" >"$tmp/names"
    while read -r name digest; do
        proof_archive read "$work/lib/$name" 16777216 "$digest" >"$1/$name" || exit 1
    done <"$tmp/names"
}

# trial SOURCE OUTPUT [INPUT] links a harness with the Arm object and runs
# it. The basenames and the object order belong to the recorded executable.
trial() {
    root=$work/trial
    mkdir "$root"
    trial_runtime "$root"
    object=$(option object)
    digest=$(proof_value "$boot" /object) || exit 1
    [ "$(proof_archive digest "$object")" = "$digest" ] || proof_die 'wrong Arm object'
    object=$(CDPATH='' cd -- "$(dirname "$object")" && pwd -P)/${object##*/}
    gmp=$(CDPATH='' cd -- "$(option gmp)" && pwd -P) || exit 1
    clang=/usr/bin/clang
    ! given clang || clang=$(option clang)
    cp "$1" "$root/features.c"
    (
        cd "$root" || exit 1
        "$clang" -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$gmp/include" features.c elf.c rts.c \
            sail.c sail_failure.c sail_config.c cJSON.c "$object" -L "$gmp/lib" -lgmp -lz -o features
    ) >&2 || proof_die 'native trial did not link'
    # The limit is processor time.
    (
        cd "$root" || exit 1
        ulimit -t 120 || exit 1
        exec ./features
    ) <"${3:-/dev/null}" >"$2" 2>"$tmp/diagnostics" || proof_die 'native trial did not finish'
    [ ! -s "$tmp/diagnostics" ] || proof_die 'unexpected native diagnostics'
    printf '"%s"' "$(proof_archive digest "$root/features")" >"$work/executable"
    rm -rf "$root"
}

# native_trial SOURCE OUTPUT [INPUT] runs a trial or takes its result from
# the issued archive, of at most $limit bytes. The digest of the executable
# is $work/executable.
native_trial() {
    if given archive; then
        proof_recorded "$(option archive)" "$(plan report)"
        proof_json "$tmp/recorded" /executable >"$work/executable"
        proof_archive read "$(option archive)/observed.bin" "${limit:-1048576}" >"$2" || exit 1
    else trial "$@"
    fi
}

# scalar_answers OUTPUT writes the expected words. $work/answers holds the
# header and the module of the evaluated answers goes to the archive.
scalar_answers() {
    proof_call "$tmp/answers" operand_trials answers "$here/operand_trials/ScalarTrialAnswers.lean.in"
    proof_split "$tmp/answers" "$work/answers" "$tmp/payload"
    words=$(proof_json "$work/answers" /0/observations)
    head -c "$((8 * words))" "$tmp/payload" >"$1"
    tail -c "+$((8 * words + 1))" "$tmp/payload" >"$2"
}

# scalar_harness SOURCE BODIES compares the scalar helpers and writes the
# C of their trial with the digests of the inspected bodies.
scalar_harness() {
    scalar_helpers "$tmp/helper.digests"
    printf '[["zCurrentInstrSet","zCurrentInstrSet"],["feature","zIsFeatureImplemented"]]' >"$tmp/labels"
    pieces "$tmp/selected" "$tmp/labels"
    text "$tmp/selected" /zCurrentInstrSet >"$tmp/actual"
    same_text "$here/operand_trials/select.c.in" "$tmp/actual"
    rows "$2" one '["$!merge","$h",{"zCurrentInstrSet":["$!digest","$s/zCurrentInstrSet"]}]' \
        h "$tmp/helper.digests" s "$tmp/selected"
    proof_archive read "$(option root)/feature-bank/report.json" 1048576 "$(proof_value "$boot" /features)" \
        >"$tmp/features" || exit 1
    holds 'feature inputs' '["$!equal",["$f/model","$f/fragments/zIsFeatureImplemented"],
        ["$p/formals/model",["$!digest","$s/feature"]]]' f "$tmp/features" p "$stages" s "$tmp/selected"
    rows "$tmp/slots" one '"$f/features"' f "$tmp/features"
    model_interface "$tmp/layout"
    trials=$here/operand_trials
    proof_call "$1" operand_trials scalar-c "$trials/expected.json" "$arm/model.c" "$tmp/layout" \
        "$trials/scalar.c.in" "$arm/text" "$tmp/slots"
}

trials_stage() {
    arm_inputs
    scalar_harness "$data/scalar.c" "$work/bodies"
    scalar_answers "$work/expected" "$data/ScalarTrialAnswers.lean"
    local_modules local
    mkdir "$tmp/runtime.files"
    trial_runtime "$tmp/runtime.files"
    native_trial "$data/scalar.c" "$data/observed.bin"
    proof_call "$tmp/same" operand_trials compare "$data/observed.bin" "$work/expected"
    if given lean-bin; then
        proof_lean "$(option lean-bin)"
        proof_replay "$data" "$work/proof" 1
        proof_validate "$data" "$work/proof/logs"
        [ "$audited" = 61 ] || proof_die 'proof dependencies'
        echo "Lean and leanchecker verified $audited declarations."
    fi
    proof_json "$work/answers" /1 >"$tmp/scans"
    proof_json "$work/answers" /2 >"$tmp/routes"
    table scans "$tmp/scans"
    table routes "$tmp/routes"
    rows "$tmp/summary" one '["$!merge","$a/0",{"model":"$p/formals/model","object":"$b/object",
        "features":"$b/features","runtime":"$b/runtime","executable":"$x","bodies":"$d"}]' \
        a "$work/answers" p "$stages" b "$boot" x "$work/executable" d "$work/bodies"
    report_pin=$(plan report)
    proof_archive seal compact "$data" "$tmp/summary" >/dev/null || exit 1
    deliver
    echo 'Checked 112 scans, 15872 instruction and IT replies each, one MemOp choice' \
        "and 21 negative controls. $(pin trials)"
}

# condition_steps CODE OUTPUT reads the statements of ConditionHolds.
condition_steps() {
    proof_call "$tmp/normal.c" condition_programs c-source "$1"
    proof_call "$tmp/tree" body_syntax function c "$tmp/normal.c"
    proof_json "$tmp/tree" /2 >"$2"
}

# condition_module BASE CODE OUTPUT
# The prior proof uses fixed local names. Verify the renamed form and its
# declaration controls before generating the observed module.
condition_module() {
    folder=$here/condition_programs
    condition_steps "$2" "$tmp/steps"
    proof_call "$tmp/renamed.c" condition_programs rename "$tmp/steps" "$folder/locals.json" "$2"
    same_text "$2" "$tmp/renamed.c"
    condition_steps "$tmp/renamed.c" "$tmp/steps"
    proof_call "$tmp/declared" condition_programs declarations "$tmp/steps" "$folder/locals.json"
    rejected=$(proof_archive count "$folder/locals.json")
    echo "Rejected $rejected changed ConditionHolds local types."
    proof_call "$tmp/condition.sail" condition_programs sail-source "$1"
    proof_archive strings "$tmp/condition.sail" "$tmp/renamed.c" >"$tmp/request"
    proof_call "$tmp/edited" condition_programs syntax "$tmp/request" "$folder/edits.json"
    rows "$tmp/request" map "$tmp/edited" '["function",["$!if","$/0","c","sail"],"$/1"]'
    proof_call "$tmp/parsed" body_syntax batch "$tmp/request"
    holds 'unsupported condition source' '["$!every","$t","$/0"]' t "$tmp/parsed"
    rows "$tmp/trees" map "$tmp/parsed" '"$/1/2"'
    proof_call "$3" condition_programs observed "$tmp/trees" "$folder/locals.json" "$folder/edits.json"
}

condition_stage() {
    entry=$here/condition_entry
    proof_pinned writes "$(option writes)" "$(pin writes)"
    proof_pinned operands "$(option root)/execution-operands" "$operands"
    formals_parent
    arm_bodies
    printf '[["pass","zConditionPassed"],["get","zAArch32_CurrentCond"],["holds","zConditionHolds"]]' \
        >"$tmp/labels"
    pieces "$tmp/fixed" "$tmp/labels"
    for name in pass get holds; do text "$tmp/fixed" /$name >"$tmp/$name.c"; done
    proof_call "$tmp/support" condition_entry support "$arm/src/v8_base.sail" "$arm/src/fetch.sail" \
        "$tmp/pass.c" "$entry/PASS.c.in" "$tmp/get.c" "$entry/GET.c.in"
    local_modules local
    condition_module "$arm/src/v8_base.sail" "$tmp/holds.c" "$data/ConditionObserved.lean"
    cmp -s "$parent/writes/ExecutionOperands.lean" "$parent/operands/ExecutionOperands.lean" ||
        proof_die 'different basis'
    from=writes
    modules_of ExecutionWrites ExecutionOperands
    rows "$tmp/labels" map "$parent/formals/sites.json" '["$/0","$/0"]'
    pieces "$tmp/code" "$tmp/labels"
    rows "$tmp/gated" one '["$!where","$l",["$!any",["$!has","$b/{/0}/2","ConditionPassed"],
        ["$!has","$c/{/0}","zConditionPassed"]]]' l "$tmp/labels" b "$arm/callers.json" c "$tmp/code"
    rows "$tmp/request" map "$tmp/gated" '["$/0","$b/{/0}/0","$b/{/0}/1","$b/{/0}/2","$c/{/0}","$s/{/0}"]' \
        b "$arm/callers.json" c "$tmp/code" s "$parent/formals/sites.json"
    proof_call "$tmp/domain" condition_entry domain "$tmp/request" "$entry/OUTER.c.in"
    for part in 0:gates 1:params 2:targets 3:calls 4:positions; do
        proof_json "$tmp/domain" "/${part%:*}" >"$tmp/${part#*:}"
    done
    proof_archive array "$tmp/gates" "$parent/writes/bindings.json" "$parent/writes/locals.json" \
        "$parent/writes/traces.json" >"$tmp/request"
    proof_call "$tmp/uses" condition_entry uses "$tmp/request"
    model_interface "$tmp/layout"
    proof_call "$data/harness.c" condition_entry harness "$arm/model.c" "$tmp/layout" "$tmp/params" \
        "$entry/NATIVE.c.in"
    native_trial "$data/harness.c" "$data/observed.bin"
    proof_archive count "$tmp/gates" >"$tmp/size"
    proof_call "$tmp/expected" condition_entry observations "$tmp/size"
    cmp -s "$tmp/expected" "$data/observed.bin" || proof_die 'wrong native gate reply or skip'
    table gates "$tmp/gates"
    table uses "$tmp/uses"
    size=$(cat "$tmp/size")
    rows "$tmp/summary" one "{\"model\":\"\$p/formals/model\",\"signatures\":\"\$p/formals/report\",
        \"writes\":\"\$p/writes/report\",\"object\":\"\$b/object\",\"executable\":\"\$x\",
        \"helper\":[\"\$!digest\",\"\$f/holds\"],\"decoders\":$size,\"targets\":\"\$t\",\"calls\":\"\$c\",
        \"arguments\":\"\$a\",\"mutations\":$((3 * size + 39)),\"native_conditions\":256,
        \"skipped\":$((112 * size))}" p "$stages" b "$boot" x "$work/executable" f "$tmp/fixed" \
        t "$tmp/targets" c "$tmp/calls" a "$tmp/positions"
    seal 1 '' <"$tmp/summary"
    echo 'Checked 1,022 conditional decoders, 256 NZCV/condition pairs and 114,464 native skips.'
}
