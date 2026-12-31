# Shell operations shared by the branch, memory and operand replays.
# Source this file after proof_host.sh, with `here` and `work` set. Makoto
# readers own every pin and comparison. These functions join the checked
# module sets, start the readers and Lean, and pass refusals on as status 1.
#
# A module set is a JSON object from module names to source text.

branch_body_modules='BodyPrimitives BodyPlan BodySites BodyTrajectory CarryBody CarryBodyProof
CarryBodySail CarryBodyCells CarryBodyC CarryBodyChecked CarryBodySites'
branch_effect_modules='EffectLemmas EffectLogic EffectTrajectory ConditionCode ConditionProof
ConditionSites ConditionTrajectory ConditionPrefix ConditionCensus ConditionBranches
ConditionTransfers ConditionCoverage'
branch_local_modules='BranchHelper BranchObserved BranchChecked BranchExecution'
branch_axioms='depends on axioms: [propext, Classical.choice, Quot.sound]'

# branch_attempt COMMAND... sets `outcome` to the status of a command that
# may be refused. A function in a condition runs without `set -e`, so a
# failed step in it would pass unnoticed. Here every failed step ends the
# command. Do not call this function in a condition either.
branch_attempt() {
    set +e
    (set -e; "$@")
    outcome=$?
    set -e
}

# branch_refused COMMAND... runs a control. `outcome` is 1 if a Makoto
# reader refused its input and 0 if the command succeeded. Every other
# failure ends the script. A missing reader, a failed copy or a killed
# program says nothing about the input.
branch_refused() {
    rm -f "$work/tmp/refused"
    set +e
    (
        set -e
        proof_call() { branch_reader "$@"; }
        "$@"
    ) >"$work/tmp/attempt" 2>&1
    outcome=$?
    set -e
    [ "$outcome" != 0 ] || return 0
    if [ ! -e "$work/tmp/refused" ]; then cat "$work/tmp/attempt" >&2; proof_die 'a control did not run'; fi
    outcome=1
}

# branch_reader OUTPUT PACKAGE ARGUMENT... takes the place of proof_call in
# a control. A reader refuses with status 1 and prints no reply.
branch_reader() {
    reply=$1 package=$2
    proof_reader "$2"
    shift 2
    : >"$reply"
    code=0
    "$reader" "$@" >"$reply" 2>"$work/reason" || code=$?
    cat "$work/reason"
    if [ "$code" = 1 ] && [ ! -s "$reply" ]; then
        : >"$work/tmp/refused"
        exit 1
    fi
    if [ "$code" != 0 ] || [ ! -s "$reply" ]; then proof_die "$package ended with status $code"; fi
}

# branch_answer OUTPUT COMMAND... keeps the answer of a reader that prints
# its own refusal. Status 0 without an answer comes from a failed reader.
branch_answer() {
    answer_file=$1
    shift
    "$@" >"$answer_file" || exit 1
    [ -s "$answer_file" ] || proof_die "no answer from ${1##*/}"
}

# branch_file OUTPUT FILE LIMIT REASON reads one regular file. No bytes are
# the right answer only for an empty file.
branch_file() {
    proof_reader path_controls
    "$reader" file "$2" "$3" >"$1" 2>/dev/null || proof_die "$4"
    [ -s "$1" ] || [ ! -s "$2" ] || proof_die "$4"
}

# branch_pinned FILE SHA256 REASON
branch_pinned() {
    [ "$(proof_archive digest "$1")" = "$2" ] || proof_die "$3"
}

# branch_canonical INPUT OUTPUT sorts the keys and escapes to ASCII.
branch_canonical() { jq -acS . "$1" >"$2" || exit 1; }

# branch_names SET OUTPUT lists the module names in their given order.
branch_names() { jq -ac 'keys_unsorted' "$1" >"$2"; }

# branch_join OUTPUT SET... joins disjoint module sets.
branch_join() {
    joined=$1
    shift
    jq -acs 'add' "$@" >"$joined"
}

# branch_shared FIRST SECOND REASON refuses a module in both sets.
branch_shared() {
    jq -en --slurpfile a "$1" --slurpfile b "$2" \
        '[$a[0] | keys[] | select(. as $k | $b[0] | has($k))] == []' >/dev/null || proof_die "$3"
}

# branch_local SET REASON MODULE... compares modules with this checkout.
branch_local() {
    set_file=$1
    reason=$2
    shift 2
    for name do
        branch_file "$work/tmp/local" "$here/$name.lean" 1048576 "$branch_missing"
        jq -ej --arg k "$name" '.[$k] // error("missing module")' "$set_file" >"$work/tmp/saved" 2>/dev/null ||
            proof_die "missing module $name"
        cmp -s "$work/tmp/saved" "$work/tmp/local" || proof_die "$reason $name"
    done
}

# branch_closure SET ROOT OUTPUT lists the modules that a root reaches.
branch_closure() {
    branch_canonical "$1" "$work/tmp/sources"
    proof_call "$3" dispatch_tables closure "$2" "$work/tmp/sources"
}

# branch_complete SET ROOT REASON requires a root to reach every module.
branch_complete() {
    branch_closure "$1" "$2" "$work/tmp/reached"
    jq -en --slurpfile a "$work/tmp/reached" --slurpfile b "$1" '($a[0] | unique) == ($b[0] | keys)' \
        >/dev/null || proof_die "$3"
}

# branch_direct FILE OUTPUT
# Only authenticated trajectory text and local handlers enter body replay.
branch_direct() {
    proof_call "$work/tmp/bundle" trajectory_checks bundle "$1"
    proof_call "$work/tmp/handlers" carry_audit handlers "$here"
    proof_call "$work/tmp/extended" trajectory_checks extend "$work/tmp/bundle" "$work/tmp/handlers"
    proof_call "$work/tmp/direct" dispatch_tables closure SailDirect "$work/tmp/extended"
    proof_call "$2" carry_audit closure "$work/tmp/extended" "$work/tmp/direct" "$work/tmp/direct"
}

# branch_bodies BASE FILE OUTPUT adds the checked instruction bodies.
branch_bodies() {
    branch_file "$work/tmp/bodies" "$2" 1048576 'bad body sources'
    branch_pinned "$work/tmp/bodies" 03a122631f4273a3f264a54cc119448675d3a88a915f05695dab22e4e3425be8 \
        'different body sources'
    branch_missing='missing local source'
    branch_local "$work/tmp/bodies" 'local body changed' $branch_body_modules
    branch_shared "$work/tmp/bodies" "$1" 'shadowed module'
    branch_join "$3" "$1" "$work/tmp/bodies"
    branch_complete "$3" BodyTrajectory 'unused source module'
}

# branch_effects BODIES FILE OUTPUT adds the checked effect proofs.
branch_effects() {
    branch_file "$work/tmp/effects" "$2" 1048576 'bad effect sources'
    branch_pinned "$work/tmp/effects" 701ab39c8482027a906ba924a10b802cd64479387a1b6b704928a9b05d53648f \
        'different effect proofs'
    branch_missing='missing effect source'
    branch_local "$work/tmp/effects" 'local effect proof changed' $branch_effect_modules
    branch_shared "$work/tmp/effects" "$1" 'shadowed body proof'
    branch_join "$3" "$1" "$work/tmp/effects"
    branch_complete "$3" ConditionCoverage 'unused effect proof'
}

# branch_dependencies DIRECTORY BASE OUTPUT
# Write the direct modules and all 809 modules of the correspondence.
branch_dependencies() {
    branch_direct "$1/trajectory.json" "$2"
    branch_bodies "$2" "$1/bodies.json" "$work/tmp/assembled"
    branch_effects "$work/tmp/assembled" "$1/effects.json" "$3"
    branch_names "$3" "$work/tmp/names"
    proof_call "$work/tmp/reply" memory_archive prior "$work/tmp/names"
}

# branch_memory SOURCE DEPS OUTPUT checks the memory extension.
branch_memory() {
    branch_names "$2" "$work/tmp/names"
    proof_call "$3" memory_archive extension "$here" "$work/tmp/names" "$1"
    branch_join "$work/tmp/connected" "$2" "$3"
    branch_closure "$work/tmp/connected" MemoryCallsControls "$work/tmp/reached"
    branch_names "$work/tmp/connected" "$work/tmp/names"
    proof_call "$work/tmp/reply" memory_archive connected "$work/tmp/names" "$work/tmp/reached"
}

# branch_operands SOURCE DEPS OUTPUT checks the operand extension.
branch_operands() {
    proof_call "$3" branch_archive extension "$here" "$1"
    branch_join "$work/tmp/connected" "$2" "$3"
    branch_closure "$work/tmp/connected" BranchOperandsControls "$work/tmp/reached"
    branch_names "$work/tmp/connected" "$work/tmp/names"
    proof_call "$work/tmp/reply" branch_archive closure "$work/tmp/names" "$work/tmp/reached"
}

# branch_replay SET DIRECTORY JOBS OUTPUT [STACK]
# Compile every module and check it with leanchecker. Keep the logs.
branch_replay() {
    mkdir "$2"
    branch_canonical "$1" "$work/tmp/sources"
    proof_call "$work/tmp/plan" kernel_bundle plan "$work/tmp/sources" "$2"
    cp "$work/tmp/plan" "$2/plan"
    total=$(jq length "$1") || exit 1
    sh "$here/kernel_bundle/collect.sh" "$2" "$lean" "$3" "${5:-262144}" "$total" ||
        proof_die 'incomplete kernel replay'
    proof_call "$4" carry_audit reports "$2" "$work/tmp/sources" "$2/complete"
}

# branch_theorem REPORTS MODULE NAME REASON finds one axiom report line.
branch_theorem() {
    jq -er --arg k "$2" '.[$k]' "$1" >"$work/tmp/log" 2>/dev/null || proof_die "missing report $2"
    grep -Fqx "'NiuePay.$3' $branch_axioms" "$work/tmp/log" || proof_die "$4"
}

# branch_select REPORTS SET OUTPUT takes the reports of a module set.
branch_select() {
    jq -acS --slurpfile s "$2" '. as $r | $s[0] | with_entries(.value = $r[.key])' "$1" >"$3"
    jq -e 'all(.[]; type == "string")' "$3" >/dev/null || proof_die 'missing report'
}

# branch_verify REPORTS BASE checks the logs of the 809 modules.
branch_verify() {
    branch_select "$1" "$2" "$work/tmp/first"
    proof_call "$work/tmp/reply" trajectory_checks verify direct "$work/tmp/first"
    jq -acS 'with_entries(select(.key | startswith("Effect") or startswith("Condition")))' "$1" \
        >"$work/tmp/effect"
    branch_pinned "$work/tmp/effect" a4862dbe1e48ec678d023aaffbb58c0e43c061333297707984b28bb502543d85 \
        'different effect reports'
    branch_theorem "$work/tmp/effect" EffectTrajectory Effects.everyStep 'missing effect conclusion'
    for row in ConditionBranches:BranchCalls.sites ConditionTransfers:Transfers.everyStep \
        ConditionPrefix:Prefix.arbitrary ConditionCoverage:Prefix.covered ConditionCoverage:Prefix.last; do
        branch_theorem "$work/tmp/effect" "${row%%:*}" "${row#*:}" "missing conclusion ${row#*:}"
    done
    for name in retail everyStep; do
        branch_theorem "$work/tmp/effect" ConditionTrajectory "Condition.$name" "missing condition theorem $name"
    done
    jq -acS --slurpfile b "$2" --slurpfile e "$work/tmp/effect" \
        'with_entries(select(.key as $k | ($b[0] | has($k) | not) and ($e[0] | has($k) | not)))' "$1" \
        >"$work/tmp/extra"
    branch_pinned "$work/tmp/extra" 094171e9e7ce1f40b28a3f862be552dff79ba2c82acd512c26ed69a695fb5f73 \
        'different body reports'
    for row in BodySites:faithful BodySites:verifiedEq BodyTrajectory:retail BodyTrajectory:everyStep; do
        branch_theorem "$work/tmp/extra" "${row%%:*}" "Body.${row#*:}" "missing theorem ${row#*:}"
    done
}

# branch_extension BRANCH_REPORTS MEMORY_REPORTS
branch_extension() {
    branch_canonical "$1" "$work/tmp/first"
    branch_canonical "$2" "$work/tmp/second"
    proof_call "$work/tmp/reply" branch_tables reports "$work/tmp/first"
    proof_call "$work/tmp/count" memory_reports verify "$work/tmp/second"
    total=$(cat "$work/tmp/count") || exit 1
    proof_call "$work/tmp/reply" memory_archive dependency "$total" "$work/tmp/second"
}

# branch_ledger REPORTS REASON
# Check the logs of all 827 prior modules against the saved branch report.
branch_ledger() {
    branch_select "$1" "$work/prior/full" "$work/first"
    branch_verify "$work/first" "$work/prior/base"
    branch_select "$1" "$work/prior/branch" "$work/earlier"
    branch_select "$1" "$work/prior/memory" "$work/memory-logs"
    branch_extension "$work/earlier" "$work/memory-logs"
    cmp -s "$work/earlier" "$work/prior/branch-logs" || proof_die "$2"
}

# branch_cached SET OBJECTS compares a trusted cache with its sources.
branch_cached() {
    branch_canonical "$1" "$work/tmp/first"
    proof_call "$work/tmp/reply" memory_archive cache "$2" "$work/tmp/first"
}

# branch_models MODELS OUTPUT adds the projected tables to the local proofs.
branch_models() {
    branch_canonical "$1" "$work/tmp/first"
    proof_call "$work/tmp/observed" branch_tables models "$work/tmp/first"
    echo '{}' >"$2"
    for name in $branch_local_modules; do
        if [ "$name" = BranchObserved ]; then cp "$work/tmp/observed" "$work/tmp/source"
        else branch_file "$work/tmp/source" "$here/$name.lean" 1048576 'bad helper source'; fi
        jq -ac --arg k "$name" --rawfile v "$work/tmp/source" '.[$k] = $v' "$2" >"$work/tmp/next"
        mv "$work/tmp/next" "$2"
    done
}

# branch_inputs DIRECTORY
# Leave the direct modules, all modules and the requests of the pinned
# correspondence in $work/prior.
branch_inputs() {
    mkdir -p "$work/prior"
    branch_dependencies "$1" "$work/prior/base" "$work/prior/full"
    branch_file "$work/prior/observations" "$1/arm64/observations.json" 16777216 'bad observations'
    branch_pinned "$work/prior/observations" e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de \
        'different trajectory'
    [ "$(jq length "$work/prior/full")" = 809 ] || proof_die 'different trajectory'
    jq -acS .requests "$work/prior/observations" >"$work/prior/requests"
}

# branch_prior DIRECTORY
# Authenticate the projected branch sources against the correspondence.
# Leave the memory modules, branch modules and the saved report in $work/prior.
branch_prior() {
    branch_inputs "$1"
    branch_file "$work/prior/logs" "$1/all-reports.json" 8388608 'bad reports'
    branch_file "$work/tmp/calls" "$1/arm64/memory/memory-calls.json" 2097152 'bad memory input'
    branch_memory "$work/tmp/calls" "$work/prior/full" "$work/prior/memory"
    branch_file "$work/prior/memory-logs" "$1/arm64/memory/memory-reports.json" 1048576 'bad memory reports'
    branch_file "$work/prior/report" "$1/arm64/branches.json" 1048576 'missing branch report'
    branch_pinned "$work/prior/report" 036f49aa0b9d49d53930406a70b496b978c84c6548786d63b75fa657354be253 \
        'changed branch report'
    jq -acS .probes "$work/prior/report" >"$work/tmp/probes"
    proof_call "$work/tmp/reply" branch_tables probe "$work/tmp/probes"
    jq -acS .models "$work/prior/report" >"$work/tmp/models"
    branch_models "$work/tmp/models" "$work/prior/branch"
    branch_join "$work/tmp/files" "$work/prior/full" "$work/prior/memory" "$work/prior/branch"
    branch_closure "$work/tmp/files" BranchExecution "$work/tmp/reachable"
    jq -acSn --slurpfile full "$work/prior/full" --slurpfile logs "$work/prior/logs" \
        --slurpfile extra "$work/prior/branch" --slurpfile files "$work/tmp/files" \
        --slurpfile reached "$work/tmp/reachable" '
        def names: map_values(null);
        {trajectory: ($full[0] | names), reports: ($logs[0] | names), sources: $extra[0],
         modules: ($files[0] | names), reachable: ([$reached[0][] | {(.): null}] | add)}' >"$work/tmp/parents"
    proof_call "$work/tmp/scenarios" branch_trials scenarios "$work/prior/requests"
    proof_call "$work/tmp/reply" branch_tables replay "$work/prior/report" "$work/tmp/parents" "$work/tmp/scenarios"
    branch_verify "$work/prior/logs" "$work/prior/base"
    jq -acS .reports "$work/prior/report" >"$work/prior/branch-logs"
    branch_extension "$work/prior/branch-logs" "$work/prior/memory-logs"
}

# branch_warm DIRECTORY MODULES ORDER OUTPUT
# Compile an extension over checked objects that the caller has linked.
branch_warm() {
    proof_call "$work/tmp/order" branch_archive stage "$1" "$2" "$3"
    sh "$here/memory_archive/replay.sh" "$1" "$lean" <"$work/tmp/order" || exit 1
    proof_call "$4" branch_archive logs "$1" "$2" "$work/tmp/order"
}

# branch_link DIRECTORY SET OBJECTS
# Link only the checked module names, so that other cache entries stay off
# the Lean search path. The caller still has to trust the objects.
branch_link() {
    objects=$(CDPATH='' cd -- "$3" && pwd -P) || exit 1
    branch_cached "$2" "$objects"
    jq -r 'keys[]' "$2" >"$work/tmp/links"
    while IFS= read -r name; do
        ln -s "$objects/$name.olean" "$1/$name.olean" || exit 1
    done <"$work/tmp/links"
}

# branch_parse NAME c|sail TEXT OUTPUT
# Pair the parameters of a helper with its statements and relative jumps.
branch_parse() {
    proof_call "$work/tmp/body" branch_routes body "$2" "$1" "$3"
    proof_call "$work/tmp/tree" body_syntax code "$2" "$work/tmp/body"
    [ -s "$work/manifest" ] || proof_call "$work/manifest" branch_routes manifest
    jq -ac --arg k "$1" --slurpfile m "$work/manifest" '
        $m[0][1][$k][0] as $args |
        [(if $args == "()" then [] else ($args | ltrimstr("(") | rtrimstr(")") | split(", ")) end), .]' \
        "$work/tmp/tree" >"$4"
}

# branch_project PARTS c|sail MODE OUTPUT
# PARTS holds the text of the eight helpers and the reset destination. MODE
# is sail, generated for a listed C model or rebound for a newer one.
branch_project() {
    [ -s "$work/manifest" ] || proof_call "$work/manifest" branch_routes manifest
    echo '[]' >"$work/tmp/rows"
    helpers=$(jq -r '.[1] | keys_unsorted[]' "$work/manifest") || exit 1
    for name in $helpers; do
        jq -ej --arg k "$name" '.[$k]' "$1" >"$work/tmp/helper" || proof_die "missing helper $name"
        branch_parse "$name" "$2" "$work/tmp/helper" "$work/tmp/parsed"
        jq -ac --arg k "$name" --slurpfile p "$work/tmp/parsed" '. + [[$k] + $p[0]]' "$work/tmp/rows" \
            >"$work/tmp/next"
        mv "$work/tmp/next" "$work/tmp/rows"
    done
    reset=$(jq -r .reset "$1") || exit 1
    proof_call "$4" branch_routes "$3" "$reset" "$work/tmp/rows"
}

# branch_snapshot FILE DIRECTORY unpacks the pinned model as armv9.c.
branch_snapshot() {
    mkdir "$work/tmp/snapshot"
    proof_reader sail_snapshot
    "$reader" snapshot "$1" "$work/tmp/snapshot" >/dev/null 2>&1 || proof_die 'wrong Arm emulator snapshot'
    # The reader prints nothing. Its answer is the file.
    [ -s "$work/tmp/snapshot/armv9.c.gz" ] || proof_die 'wrong Arm emulator snapshot'
    gzip -dc "$work/tmp/snapshot/armv9.c.gz" >"$work/tmp/snapshot/model" || exit 1
    "$reader" model "$work/tmp/snapshot/model" "$2" >/dev/null 2>&1 || proof_die 'wrong Arm model'
    if [ ! -s "$2/armv9.c" ] || [ ! -s "$2/arm_snapshot.h" ]; then proof_die 'wrong Arm model'; fi
    rm -rf "$work/tmp/snapshot"
}

# branch_cold_memory DIRECTORY MODULES OBJECTS OUTPUT
# Rebuild the memory extension over a trusted cache of its dependencies.
branch_cold_memory() {
    mkdir "$1"
    branch_canonical "$2" "$work/tmp/first"
    proof_call "$work/tmp/order" memory_archive stage "$1" "$work/tmp/first"
    sh "$here/memory_archive/replay.sh" "$1" "$lean" "$3" <"$work/tmp/order" || exit 1
    proof_call "$4" memory_archive logs "$1"
}
