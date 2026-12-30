#!/bin/sh
# Rebuild and replay complete Arm instruction dispatch against the Sail
# 0.19 packet. The native readers own the parsed decoders, comparisons,
# negative controls and reports. This file selects their inputs and starts
# Clang, the probes and Lean. The digests are in dispatch_pins.json.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# shellcheck source=formal/native/reconciliation/proof_host.sh
. "$here/proof_host.sh"
# shellcheck source=formal/native/reconciliation/step_host.sh
. "$here/step_host.sh"
# shellcheck source=formal/native/reconciliation/dispatch_host.sh
. "$here/dispatch_host.sh"

usage() {
    cat <<'END'
usage: dispatch_audit.sh PACKET (--out DIR --lean-bin DIR --gmp PREFIX [--jobs N] | --archive DIR)
       dispatch_audit.sh --retail --packet DIR --bundle DIR --dispatch DIR
                         (--out DIR --lean-bin DIR [--jobs N] [--trusted PRIOR DISPATCH] | --archive DIR)
       dispatch_audit.sh --signatures --packet DIR --model FILE (--out DIR | --archive DIR)
       dispatch_audit.sh --execution --packet DIR --model FILE (--out DIR | --archive DIR)
       dispatch_audit.sh --linked --dispatch DIR --wrappers DIR --pending DIR --selection FILE
                         (--out DIR --lean-bin DIR [--jobs 1..4] | --archive DIR)
       dispatch_audit.sh --bindings --packet DIR --arm DIR --formals FILE --selection FILE
                         (--out DIR --lean-bin DIR [--jobs 1..5] | --archive DIR)
       dispatch_audit.sh --reset-faults --packet DIR --reference DIR --model FILE --build FILE
                         (--out DIR --work DIR --gmp PREFIX --clang FILE --object FILE | --archive DIR)
       dispatch_audit.sh --reset-faults --controls --packet DIR --reference DIR --archive DIR

  --out      fresh proof and native run, in a new folder
  --archive  extract the inputs again and validate the earlier data only
  --trusted  link checked objects of both parents instead of a new replay
END
}
bad() { usage >&2; printf 'dispatch_audit.sh: %s\n' "$*" >&2; exit 2; }
mode='' controls='' original='' jobs=2 bundle='' prior='' support=''
packet='' arm='' model='' formals='' selection='' dispatch='' wrappers='' pending='' lean_bin='' gmp=''
reference='' build='' work_dir='' clang='' object='' out='' archive=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --retail|--signatures|--execution|--linked|--bindings|--reset-faults)
            [ -z "$mode" ] || bad 'choose one mode'
            mode=${1#--}; shift; continue ;;
        --controls) controls=1; shift; continue ;;
        --trusted)
            [ "$#" -ge 3 ] && [ -n "$2" ] && [ -n "$3" ] || bad '--trusted needs two folders'
            prior=$2 support=$3; shift 3; continue ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -gt 1 ] || bad "$1 needs a value"; option=$1 value=$2; shift 2 ;;
        *) [ -z "$original" ] && [ -n "$1" ] || bad 'expected one packet folder'; original=$1; shift; continue ;;
    esac
    [ -n "$value" ] || bad "$option needs a value"
    case $option in
        --packet) packet=$value ;;
        --bundle) bundle=$value ;;
        --arm) arm=$value ;;
        --model) model=$value ;;
        --formals) formals=$value ;;
        --selection) selection=$value ;;
        --dispatch) dispatch=$value ;;
        --wrappers) wrappers=$value ;;
        --pending) pending=$value ;;
        --lean-bin) lean_bin=$value ;;
        --gmp) gmp=$value ;;
        --jobs) jobs=$value ;;
        --reference) reference=$value ;;
        --build) build=$value ;;
        --work) work_dir=$value ;;
        --clang) clang=$value ;;
        --object) object=$value ;;
        --out) out=$value ;;
        --archive) archive=$value ;;
        *) bad "unknown option $option" ;;
    esac
done
if [ -n "$out" ] && [ -n "$archive" ]; then bad 'use one of --out and --archive'; fi
[ -n "$out$archive" ] || bad 'supply --out or --archive'
case $jobs in ''|0*|*[!0-9]*|???*) bad 'invalid number of Lean workers' ;; esac
if [ "$mode" != reset-faults ] && [ -n "$controls$reference$work_dir$clang$object$build" ]; then
    bad 'these options require --reset-faults'
fi
[ "$mode" = retail ] || [ -z "$prior" ] || bad '--trusted is available only with --retail'
if [ -n "$mode" ] && [ -n "$original" ]; then bad 'only the full replay takes a packet folder'; fi
need() { # NAME VALUE...
    names=$1
    shift
    for value do [ -n "$value" ] || bad "supply $names"; done
}
case $mode in
    '')
        [ -n "$original" ] && [ -z "$packet" ] || bad 'supply the dispatch packet'
        packet=$original
        [ -z "$out" ] || need '--lean-bin and --gmp' "$lean_bin" "$gmp" ;;
    retail) need '--bundle --packet and --dispatch' "$bundle" "$packet" "$dispatch" ;;
    signatures|execution) need '--packet and --model' "$packet" "$model" ;;
    linked)
        need '--dispatch --wrappers --pending --selection' "$dispatch" "$wrappers" "$pending" "$selection"
        [ "$jobs" -le 4 ] || bad 'invalid number of Lean workers' ;;
    bindings)
        need '--packet --arm --formals --selection' "$packet" "$arm" "$formals" "$selection"
        [ "$jobs" -le 5 ] || bad 'invalid number of Lean workers' ;;
    reset-faults)
        need '--packet and --reference' "$packet" "$reference"
        if [ -n "$controls" ]; then
            [ -n "$archive" ] || bad '--controls requires --archive'
        else
            need '--model and --build' "$model" "$build"
        fi
        [ -z "$out" ] || need 'work, GMP, Clang and Arm object' "$work_dir" "$gmp" "$clang" "$object" ;;
esac
case $mode in retail|linked|bindings) [ -z "$out" ] || need --lean-bin "$lean_bin" ;; esac

dispatch_start
if [ -n "$packet" ]; then packet=$(dispatch_folder "$packet"); fi
if [ -n "$archive" ]; then archive=$(dispatch_folder "$archive"); fi
if [ -n "$lean_bin" ]; then lean_bin=$(dispatch_folder "$lean_bin"); fi
if [ -n "$gmp" ]; then gmp=$(dispatch_folder "$gmp"); fi
collect() { mkdir "$out" || exit 1; }

# Pinned decoders of both languages. $sail and $c are the directories.
model_pin() { # PIN: copy the authenticated model
    dispatch_read "$work/model.c" "$model" 536870912 "$(dispatch_pin "$1")"
}
readers() {
    dispatch_arm "$packet"
    dispatch_source
    dispatch_generated "$work/model.c" "$work/c"
    jq -c '.[0]' "$work/source.json" >"$work/tables.json"
}

# Every edit of a decoder must be refused by a reader or the comparison.
negative_controls() {
    proof_call "$work/controls.json" dispatch_tables controls
    step=0
    jq -r '.[] | .[0] + " " + .[1]' "$work/controls.json" >"$work/controls"
    while read -r name label; do
        if [ "$name" = source ]; then data=$work/arm/src/instrs64.sail; else data=$work/c/regions/$name; fi
        proof_call "$work/tmp/changed" dispatch_tables mutate "$step" "$data"
        accepted=
        if [ "$name" = source ]; then
            proof_reader dispatch_clauses
            if refused "$reader" clause instrs64.sail "$work/tmp/changed"; then :; else accepted=1; fi
        else
            proof_reader dispatch_decode
            if refused "$reader" unit "$name" "$work/tmp/changed"; then :; else
                jq -c --arg name "$name" --slurpfile unit "$work/tmp/reply" '
                    if .[0] | has($name) then .[0][$name] = $unit[0][0] | .[1][$name] = $unit[0][1]
                    else .[2][$name] = $unit[0][0] end' "$work/c/model.json" >"$work/tmp/altered"
                proof_reader dispatch_tables
                if refused "$reader" compare "$work/source.json" "$work/tmp/altered"; then :; else accepted=1; fi
            fi
        fi
        [ -z "$accepted" ] || proof_die "accepted control $label"
        step=$((step + 1))
    done <"$work/controls"
}
refused() { # COMMAND: whether a reader refuses, which is status 1
    code=0
    "$@" >"$work/tmp/reply" 2>/dev/null || code=$?
    case $code in 0) return 1 ;; 1) return 0 ;; *) proof_die "unexpected exit of ${1##*/}" ;; esac
}

# The two wrapper modules, the corrected model and its patch.
wrapper_modules() {
    mkdir "$work/top" "$work/topdata" "$work/fixed"
    plan=$here/step_control/plan.json
    repair=$here/wrapper_repair/plan.json
    step_control compare "$plan" "$work/arm/src" "$work/model.c" "$work/top" "$work/topdata" || exit 1
    cp "$work/top/TopWrappers.lean" "$work/modules/"
    step_emission "$work/model.c" "$work/correction.patch" "$work/derived.c"
    step_read "$work/both.c" wrapper_repair both "$repair" "$work/topdata/repair.c"
    step_control corrected "$plan" "$work/model.c" "$work/both.c" "$work/fixed" || exit 1
    step_read "$work/modules/TopCorrected.lean" wrapper_repair corrected "$repair" \
        "$work/topdata/sail-graph.json" "$work/fixed/graph.json" "$here/wrapper_repair/corrected.lean.in"
}
library_modules='SailFields Dispatch DispatchExceptions TopControl TopPaths DispatchLink
TopRepair TopDepth DispatchRepaired'

extract() {
    model=$packet/toolchain/arm-v9.4-a/armv9.c
    model_pin stock
    readers
    proof_call "$work/stats.json" dispatch_tables compare "$work/source.json" "$work/c/model.json"
    negative_controls
    proof_call "$work/generated.json" dispatch_tables modules "$work/source.json" "$work/c/model.json"
    mkdir "$work/modules"
    dispatch_modules "$work/generated.json" "$work/modules"
    proof_call "$work/modules/DispatchClassification.lean" dispatch_tables classification "$work/tables.json"
    wrapper_modules
    for name in $library_modules; do dispatch_read "$work/modules/$name.lean" "$here/$name.lean" 1048576; done
    total=$(find "$work/modules" -name '*.lean' | wc -l | tr -d ' ')
    [ "$total" = 78 ] || proof_die 'unexpected module count'
    dispatch_digests "$work/modules" >"$work/digests.json"
    jq -c --slurpfile stats "$work/stats.json" --slurpfile modules "$work/digests.json" \
        --slurpfile pins "$here/dispatch_pins.json" --arg corrected "$(proof_archive digest "$work/derived.c")" \
        --arg patch "$(proof_archive digest "$work/correction.patch")" '{model: $pins[0].stock, corrected: $corrected,
            patch: $patch, inputs: $pins[0].arm, dispatch: $stats[0], controls: map(.[1]), modules: $modules[0]}' \
        "$work/controls.json" >"$work/facts.json"
    rm "$work/derived.c"
}
# The C harness and the requests and responses of the native trial.
streams() {
    while read -r name start stop; do
        [ "$start" -lt "$stop" ] || proof_die 'different scratch region'
        [ ! -s "$work/regions" ] || echo >>"$work/regions"
        cat "$work/c/regions/$name" >>"$work/regions"
    done <"$work/c/groups"
    proof_call "$work/dispatch.c" dispatch_trials harness "$work/tables.json" "$work/model.c" "$work/regions"
    proof_call "$work/streams" dispatch_trials expected "$work/source.json" "$work/c/checked.json"
    dispatch_split "$work/streams" "$work/requests" "$work/responses" "$work/expected.json"
    jq -c --arg harness "$(proof_archive digest "$work/dispatch.c")" --arg requests "$(proof_archive digest "$work/requests")" \
        --arg responses "$(proof_archive digest "$work/responses")" \
        '. + {harness: $harness, requests: $requests, responses: $responses}' "$work/expected.json" >"$work/probe.json"
}
run_probe() {
    mkdir "$work/probe"
    dispatch_library "$packet" "$work/probe/lib"
    jq -c .library "$work/library.json" >"$work/runtime.json"
    proof_call "$work/tmp/reply" dispatch_trials runtime "$work/runtime.json"
    cp "$work/dispatch.c" "$work/probe/"
    (
        cd "$work/probe"
        clang -std=gnu11 -O0 -I "$gmp/include" -Ilib dispatch.c lib/sail.c -L "$gmp/lib" -lgmp -o probe
        ./probe <"$work/requests" >"$work/observed"
    ) || proof_die 'native dispatch trial failed'
    proof_call "$work/tmp/reply" dispatch_trials check "$work/responses" "$work/observed"
}
# Combine the facts, the compiler output and the native trial.
record() { # LOGS.json PROBE.json
    jq -en --slurpfile facts "$work/facts.json" --slurpfile probe "$2" --slurpfile own "$work/probe.json" '
        ($probe[0].missing_handlers == $facts[0].dispatch.forced) and
        ($probe[0].reached == {call: 3913, U: 19, C: 26}) and ($probe[0].runs == 164361) and
        ($probe[0].harness == $own[0].harness)' >/dev/null || proof_die 'C probe coverage'
    dispatch_same "$2" "$work/probe.json" 'probe cases or outputs changed'
    proof_archive modules "$work/modules" >"$work/sources.json" || exit 1
    audited=$(dispatch_verified "$work/sources.json" "$1")
    jq -c --argjson audited "$audited" --slurpfile reports "$1" --slurpfile probe "$2" \
        '. + {audited: $audited, reports: $reports[0], probe: $probe[0]}' "$work/facts.json" >"$work/result.json"
}
full() {
    extract
    streams
    if [ -n "$out" ]; then
        proof_lean "$lean_bin"
        run_probe
        proof_replay "$work/modules" "$work/proof" "$jobs"
        dispatch_logs "$work/proof" >"$work/logs.json"
        record "$work/logs.json" "$work/probe.json"
        collect
        cp "$work/modules"/*.lean "$out/"
        dispatch_pretty "$work/result.json" "$out/report.json"
        echo 'Fresh Lean, leanchecker and native replay passed.'
    else
        dispatch_read "$work/old.json" "$archive/report.json" 1048576 "$(dispatch_pin dispatch)"
        find "$work/modules" -name '*.lean' | sed 's,.*/,,;s,\.lean$,,' >"$work/tmp/members"
        while read -r name; do
            dispatch_read "$work/tmp/old" "$archive/$name.lean" 2097152
            cmp -s "$work/tmp/old" "$work/modules/$name.lean" || proof_die "different input $name"
        done <"$work/tmp/members"
        jq -c .reports "$work/old.json" >"$work/logs.json"
        jq -c .probe "$work/old.json" >"$work/old-probe.json"
        record "$work/logs.json" "$work/old-probe.json"
        dispatch_same "$work/old.json" "$work/result.json" 'different proof inventory'
        echo 'Prior report and inputs matched. No compilers invoked.'
    fi
    echo "$total modules, $audited audited results, $(jq .probe.runs "$work/result.json") native cases"
}

# finish KEY DESCRIPTION NAME...: write or compare the collected files.
finish() {
    pin=$(dispatch_pin "$1")
    text=$2
    shift 2
    if [ -n "$out" ]; then
        mkdir -p "$(dirname "$out")"
        collect
        for name do cp "$work/data/$name" "$out/$name"; done
    else
        for name do
            if [ "$name" = report.json ]; then
                dispatch_read "$work/tmp/old" "$archive/$name" 8388608 "$pin"
            else
                dispatch_read "$work/tmp/old" "$archive/$name" 8388608
            fi
            cmp -s "$work/tmp/old" "$work/data/$name" || proof_die "changed signature audit $name"
        done
    fi
    echo "$text $(proof_archive digest "$work/data/report.json")"
}
signatures() {
    model_pin fixed
    readers
    jq -c '.[0]' "$work/c/model.json" >"$work/c/tables.json"
    set --
    for name in $dispatch_instructions; do set -- "$@" "$work/arm/$name"; done
    # shellcheck disable=SC2086
    step_list $dispatch_instructions >"$work/instructions.json"
    proof_call "$work/sail.json" dispatch_formals source "$work/instructions.json" "$@"
    [ "$(proof_archive count "$work/sail.json")" = 3939 ] || proof_die 'uncovered Sail decoder declaration'
    set --
    while read -r name; do set -- "$@" "$work/c/regions/$name"; done <<END
$(jq -r 'keys_unsorted[]' "$work/c/tables.json")
END
    proof_call "$work/c.json" dispatch_formals target "$work/model.c" "$work/c/tables.json" "$@"
    jq -c --slurpfile names "$work/instructions.json" --arg model "$(dispatch_pin fixed)" \
        '(.inputs | map({key: .[0], value: .[1]}) | from_entries) as $all |
         {model: $model, instructions: ($names[0] | map({key: ., value: $all[.]}) | from_entries)}' \
        "$work/arm.json" >"$work/inputs.json"
    proof_call "$work/documents" dispatch_formals documents "$work/tables.json" "$work/c/tables.json" \
        "$work/sail.json" "$work/c.json" "$work/inputs.json"
    dispatch_split "$work/documents" "$work/data/formals.json" "$work/data/bindings.json" "$work/data/report.json"
    finish signatures 'Matched 3,939 decoder entry signatures, 21,597 fields and 33 unit entries. Rejected 22 mutations.' \
        formals.json bindings.json report.json
}

# dimension ROW compares one generated fragment with its template. The
# independent token reader finds the name of its copy.
dimension() {
    jq -c '[.[1], .[2]]' "$1" >"$work/tmp/sizes"
    proof_call "$work/tmp/expected" execution_abi fragment "$work/tmp/sizes" "$here/execution_abi/Dimension.c.in"
    jq -j '.[0]' "$1" >"$work/tmp/raw"
    proof_call "$work/tmp/mapping" compiler_views mapping "$work/tmp/expected" "$work/tmp/raw"
    jq -c --slurpfile names "$work/tmp/mapping" '[[.[0], .[3], .[4], ($names[0].zgaz34 // "zgaz34")]]' "$1" \
        >"$work/tmp/fragment"
    proof_call "$work/tmp/reply" execution_abi dimension "$work/tmp/fragment"
}
edited() { # MODE ARGUMENTS: apply a reader to one changed case
    case $1 in
        enum)
            jq -c '[.[0]]' "$2" >"$work/tmp/names"
            jq -j '.[1]' "$2" >"$work/tmp/enums"
            proof_call "$work/tmp/reply" execution_abi enums "$work/tmp/names" "$work/base" "$work/tmp/enums" ;;
        dimension) dimension "$2" ;;
        *)
            jq -c '[.]' "$2" >"$work/tmp/case"
            proof_call "$work/tmp/reply" execution_abi "$1" "$work/tmp/case" ;;
    esac
}
execution() {
    dispatch_arm "$packet"
    # The six files in the order of the readers.
    set -- $dispatch_instructions src/prelude.sail src/v8_base.sail
    grep -Fqx "type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})" "$work/arm/src/prelude.sail" ||
        proof_die 'vector lengths'
    step_list "$@" >"$work/six.json"
    first=1
    for name do
        [ -n "$first" ] || echo
        first=
        cat "$work/arm/$name"
    done >"$work/base"
    for name in $dispatch_instructions; do jq -Rsc --arg name "$name" '[$name, .]' "$work/arm/$name"; done |
        jq -cs . >"$work/files.json"
    model_pin fixed
    proof_call "$work/spans.json" compiler_views index "$work/model.c"
    proof_call "$work/audit.json" execution_abi audit "$work/files.json" "$work/base" "$work/model.c" "$work/spans.json"
    jq -c '.dimensions[]' "$work/audit.json" >"$work/dimensions"
    while IFS= read -r row; do
        printf '%s' "$row" >"$work/row.json"
        dimension "$work/row.json"
    done <"$work/dimensions"
    dispatch_json '[.signatures, .sites, .hidden, .erased, .enums]' "$work/audit.json" >"$work/totals.json"
    proof_call "$work/report.json" execution_abi report "$work/totals.json"
    # Every edit of a retained case must be refused.
    dispatch_json .cases "$work/audit.json" >"$work/cases.json"
    proof_call "$work/edits.json" execution_abi controls "$work/cases.json"
    : >"$work/refusals"
    jq -c '.[0][]' "$work/edits.json" >"$work/edits"
    while IFS= read -r row; do
        printf '%s' "$row" >"$work/edit.json"
        jq -c '.[2]' "$work/edit.json" >"$work/changed.json"
        if (edited "$(jq -r '.[1]' "$work/edit.json")" "$work/changed.json") 2>"$work/refusal"; then
            proof_die "accepted edit $(jq -r '.[0]' "$work/edit.json")"
        fi
        jq -c --rawfile text "$work/refusal" '{key: .[0], value: ($text | gsub("^\\s+|\\s+$"; ""))}' "$work/edit.json" \
            >>"$work/refusals"
    done <"$work/edits"
    jq -cs 'if (map(.key) | unique | length) == length then from_entries else error("duplicate name") end' \
        "$work/refusals" >"$work/rejected.json" || exit 1
    jq -aScj .signatures "$work/audit.json" >"$work/data/signatures.json"
    jq -aScj .sites "$work/audit.json" >"$work/data/sites.json"
    for name in signatures sites; do echo >>"$work/data/$name.json"; done
    # The number of parameters orders the histogram, not its spelling.
    jq -c --slurpfile audit "$work/audit.json" --slurpfile rejected "$work/rejected.json" \
        --slurpfile edits "$work/edits.json" --slurpfile arm "$work/arm.json" --slurpfile names "$work/six.json" \
        --arg model "$(dispatch_pin fixed)" --arg signatures "$(proof_archive digest "$work/data/signatures.json")" \
        --arg sites "$(proof_archive digest "$work/data/sites.json")" '
        ($arm[0].inputs | map({key: .[0], value: .[1]}) | from_entries) as $all |
        . + {model: $model, inputs: ($names[0] | map({key: ., value: $all[.]}) | from_entries),
             enums: $audit[0].enums, erased: $audit[0].erased, controls: $rejected[0], boundary: $edits[0][1],
             files: {"signatures.json": $signatures, "sites.json": $sites},
             scope: ("Sail function patterns, dependent ABI shapes, ordered C declarations, " +
                     "lexical call slots and SME dimension fragments. No decoder-body, " +
                     "execution-body, path or operand-value equivalence is inferred.")}' \
        "$work/report.json" | jq -S . | jq -a --indent 2 '.arities |= (to_entries | sort_by(.key | tonumber) | from_entries)' \
        >"$work/data/report.json"
    finish execution "Matched $(jq '.signatures | length' "$work/audit.json") execution signatures and refused $(
        jq 'length' "$work/rejected.json") changes." signatures.json sites.json report.json
}

links() {
    if [ "$mode" = bindings ]; then
        dispatch_bindings "$packet" "$(dispatch_folder "$arm")" "$selection" "$formals"
        jq -cn --slurpfile pins "$here/dispatch_pins.json" --slurpfile modules "$work/digests.json" \
            '{linked: $pins[0].linked, formals: $pins[0].formals, modules: $modules[0]}' >"$work/identity.json"
        limit=1048576
    else
        dispatch=$(dispatch_folder "$dispatch")
        wrappers=$(dispatch_folder "$wrappers")
        pending=$(dispatch_folder "$pending")
        dispatch_linked "$dispatch" "$wrappers" "$pending" "$selection"
        cp "$work/files.json" "$work/more.json"
        limit=2097152
    fi
    if [ -n "$archive" ]; then
        dispatch_read "$work/old.json" "$archive/report.json" "$limit" "$(dispatch_pin "$mode")"
        dispatch_json .outputs "$work/old.json" >"$work/logs.json"
    else
        proof_lean "$lean_bin"
        mkdir "$work/modules"
        dispatch_modules "$work/files.json" "$work/modules"
        [ "$mode" = linked ] || dispatch_modules "$work/more.json" "$work/modules"
        proof_replay "$work/modules" "$work/proof" "$jobs"
        dispatch_logs "$work/proof" >"$work/logs.json"
        if [ "$mode" = bindings ]; then
            jq -c --slurpfile files "$work/files.json" \
                '. as $logs | $files[0] | with_entries(.value = $logs[.key])' "$work/logs.json" >"$work/tmp/base"
            dispatch_json .outputs "$work/base.json" >"$work/tmp/outputs"
            dispatch_same "$work/tmp/base" "$work/tmp/outputs" 'different base proof results'
            jq -c --slurpfile files "$work/more.json" \
                '. as $logs | $files[0] | with_entries(.value = $logs[.key])' "$work/logs.json" >"$work/tmp/more"
            mv "$work/tmp/more" "$work/logs.json"
        fi
    fi
    proof_call "$work/claims.json" dispatch_links "$mode" "$work/more.json" "$work/logs.json"
    if [ "$mode" = bindings ]; then combine='{claims: $claims[0]}'; else combine='$claims[0]'; fi
    jq -cn --slurpfile inputs "$work/identity.json" --slurpfile outputs "$work/logs.json" \
        --slurpfile claims "$work/claims.json" "{inputs: \$inputs[0], outputs: \$outputs[0]} + $combine" \
        >"$work/result.json"
    if [ -n "$archive" ]; then
        dispatch_same "$work/old.json" "$work/result.json" 'changed linked proof evidence'
        if [ "$mode" = bindings ]; then
            echo 'Matched 47 modules and 52 extra declarations against the linked dispatch. No Lean execution.'
        else
            echo 'Matched 87 sources and 42 additional conclusions. No Lean execution.'
        fi
    else
        collect
        dispatch_pretty "$work/result.json" "$out/report.json"
        if [ "$mode" = bindings ]; then echo "Completed 134 modules. $(proof_archive digest "$out/report.json")"
        else echo "Cold replay passed. $(proof_archive digest "$out/report.json")"; fi
    fi
}

# Join the projected retail trajectory to the dispatch proof.
retail() {
    # shellcheck source=formal/native/reconciliation/branch_host.sh
    . "$here/branch_host.sh"
    branch_prior "$(dispatch_folder "$bundle")"
    subset() { # SET NAMES OUTPUT
        jq -ac --slurpfile names "$2" '. as $all | [$names[0][] | {(.): $all[.]}] | add' "$1" >"$3"
    }
    branch_closure "$work/prior/full" BodyTrajectory "$work/reached.json"
    subset "$work/prior/full" "$work/reached.json" "$work/trajectory.json"
    dispatch=$(dispatch_folder "$dispatch")
    dispatch_read "$work/stock.json" "$dispatch/report.json" 1048576 "$(dispatch_pin dispatch)"
    jq -r '.modules | to_entries[] | .key + " " + .value' "$work/stock.json" >"$work/stock"
    mkdir "$work/stocks"
    while read -r name sum; do
        dispatch_read "$work/stocks/$name.lean" "$dispatch/$name.lean" 2097152 "$sum"
    done <"$work/stock"
    proof_archive modules "$work/stocks" >"$work/stocks.json" || exit 1
    branch_closure "$work/stocks.json" DispatchProgram "$work/reached.json"
    subset "$work/stocks.json" "$work/reached.json" "$work/program.json"
    proof_call "$work/tmp/reply" dispatch_tables shared "$work/trajectory.json" "$work/program.json"
    dispatch_read "$work/observations.json" "$packet/arm64/replay/observations.json" 2097152 "$(dispatch_pin observations)"
    dispatch_json .bindings.decoder "$work/observations.json" >"$work/decoder.json"
    dispatch_arm "$packet"
    dispatch_source
    dispatch_json '.[0]' "$work/source.json" >"$work/tables.json"
    jq -ej .BodyFunctions "$work/trajectory.json" >"$work/functions" || proof_die 'missing module BodyFunctions'
    mkdir "$work/extra"
    proof_call "$work/extra/DispatchHandlers.lean" dispatch_tables bridge "$work/tables.json" \
        "$work/functions" "$work/decoder.json"
    dispatch_read "$work/extra/DispatchRetail.lean" "$here/DispatchRetail.lean" 1048576
    proof_archive modules "$work/extra" >"$work/extra.json" || exit 1
    branch_join "$work/parents.json" "$work/trajectory.json" "$work/program.json"
    branch_join "$work/all.json" "$work/parents.json" "$work/extra.json"
    trusted=0
    if [ -n "$out" ]; then
        proof_lean "$lean_bin"
        if [ -n "$prior" ]; then
            trusted=$(jq length "$work/parents.json")
            warm
        else
            branch_replay "$work/all.json" "$work/lean" "$jobs" "$work/replayed.json"
            branch_select "$work/replayed.json" "$work/extra.json" "$work/logs.json"
        fi
    else
        dispatch_read "$work/old.json" "$archive/report.json" 1048576
        for name in DispatchHandlers DispatchRetail; do
            dispatch_read "$work/tmp/old" "$archive/$name.lean" 1048576
            cmp -s "$work/tmp/old" "$work/extra/$name.lean" || proof_die "altered $name"
        done
        dispatch_json .reports "$work/old.json" >"$work/logs.json"
        trusted=$(jq -c .trusted "$work/old.json")
    fi
    printf '%s' "$trusted" >"$work/trusted"
    proof_call "$work/result.json" dispatch_tables retail "$work/all.json" "$work/logs.json" "$work/trusted"
    if [ -n "$out" ]; then
        collect
        cp "$work/extra/DispatchHandlers.lean" "$work/extra/DispatchRetail.lean" "$out/"
        dispatch_pretty "$work/result.json" "$out/report.json"
        echo 'Replayed Lean and leanchecker.'
    else
        dispatch_same "$work/old.json" "$work/result.json" 'changed integration data'
        echo 'Recomputed sources and checked earlier conclusions. No kernel run.'
    fi
    jq -r '"\(.sources | length) modules, \(.trusted) trusted parent objects, \(.sites) sites, \(.steps) retired instructions."' \
        "$work/result.json"
}
# Checked objects are an explicit trust input. Equal source text alone does
# not establish where the supplied objects come from.
warm() {
    mkdir "$work/lean"
    for pair in "trajectory $prior" "program $support"; do
        set_file=$work/${pair%% *}.json
        folder=$(dispatch_folder "${pair#* }")
        jq -r 'keys_unsorted[]' "$set_file" >"$work/tmp/names"
        while read -r name; do
            jq -j --arg name "$name" '.[$name]' "$set_file" | cmp -s - "$folder/$name.lean" ||
                proof_die "changed dependency $name"
            [ -f "$folder/$name.olean" ] || proof_die "missing object $name"
            [ -e "$work/lean/$name.olean" ] || ln -s "$folder/$name.olean" "$work/lean/$name.olean"
        done <"$work/tmp/names"
    done
    echo '{}' >"$work/logs.json"
    for name in DispatchHandlers DispatchRetail; do
        cp "$work/extra/$name.lean" "$work/lean/"
        for tool in lean leanchecker; do
            if [ "$tool" = lean ]; then
                set -- "$lean/lean" -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
            else
                set -- "$lean/leanchecker" "$name"
            fi
            if ! (cd "$work/lean" && LEAN_PATH="$work/lean" LEAN_NUM_THREADS=1 PATH="$lean:$PATH" "$@") \
                >"$work/tmp/$tool" 2>&1 || grep -Eq 'sorryAx|ofReduceBool' "$work/tmp/$tool"; then
                echo "failed $name" >&2
                tail -c 3000 "$work/tmp/$tool" >&2
                exit 1
            fi
        done
        cat "$work/tmp/lean" "$work/tmp/leanchecker" >"$work/tmp/log"
        jq -c --arg name "$name" --rawfile text "$work/tmp/log" '.[$name] = $text' "$work/logs.json" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/logs.json"
    done
}

# Run the 23 selected encodings from reset into the constrained exception.
fault_run() { # DIRECTORY SOURCE HEADER DRIVER
    folder=$1
    mkdir "$folder"
    cp "$3" "$folder/thumb_abi.h"
    cp "$4" "$folder/$2.c"
    program_object=$object
    (
        cd "$folder"
        set -- "$clang" -O0 -DHAVE_SETCONFIG -I "$gmp/include"
        if [ -n "$launch" ]; then
            mv "$launch" armv9.c
            "$@" -w -Dmain=armv9main -c armv9.c
        fi
    ) || proof_die 'cannot compile the reset machine'
    status=0
    if [ -n "$launch" ]; then program_object=$folder/armv9.o status=86; fi
    dispatch_machine "$folder" "$2" machine "$program_object" "$clang" "$gmp"
    : >"$work/traces"
    jq -r 'to_entries[] | .key + "\t" + (.value.ram | map(tostring) | join(" "))' "$work/cases.json" >"$work/ram"
    while IFS='	' read -r name words; do
        code=0
        # The arguments are decimal numbers.
        # shellcheck disable=SC2086
        (cd "$folder" && ./machine $words) </dev/null >"$work/tmp/stdout" 2>"$work/tmp/stderr" || code=$?
        [ ! -s "$work/tmp/stderr" ] && [ "$code" = "$status" ] || proof_die "wrong exception status $name"
        [ -z "$launch" ] || echo "$name $code $(tail -n 1 "$work/tmp/stdout" | tail -c 101)"
        jq -Rsc --arg name "$name" '{key: $name, value: .}' "$work/tmp/stdout" >>"$work/traces"
    done <"$work/ram"
    jq -cs from_entries "$work/traces" >"$work/tmp/traces"
    program=$(proof_archive digest "$folder/machine")
    object_digest=$(proof_archive digest "$program_object")
    if [ -n "$launch" ]; then
        jq -c --slurpfile out "$work/tmp/traces" 'with_entries(.key as $k | .value.stdout = $out[0][$k])' \
            "$work/cases.json" >"$work/tmp/rows"
        dispatch_pretty "$work/tmp/rows" "$folder/traces.json"
        jq -c --arg model "$(proof_archive digest "$folder/armv9.c")" --arg object "$object_digest" \
            --arg program "$program" --arg compiler "$("$clang" --version | head -n 1)" \
            '{model: $model, inputs: .runtime, compiler: $compiler, object: $object, program: $program}' \
            "$here/top_probes/abi.json" >"$work/tmp/rows"
        dispatch_pretty "$work/tmp/rows" "$folder/build.json"
    else
        dispatch_pretty "$work/tmp/traces" "$folder/exits.json"
        jq -cn --arg model "$(proof_archive digest "$model")" --arg object "$object_digest" --arg program "$program" \
            --arg header "$(proof_archive digest "$3")" --arg driver "$(proof_archive digest "$4")" \
            '{model: $model, object: $object, program: $program, header: $header, driver: $driver}' >"$work/tmp/rows"
        dispatch_pretty "$work/tmp/rows" "$folder/repaired.json"
    fi
}
reset_faults() {
    step_pin "$here/thumb_trials/plan.json" 6351a12087a3f337139a274ce4818c7c55c09fb9890934d1adc431f02a39830b
    step_pin "$here/top_probes/abi.json" 094e9296af96fdfb11efa69fa45eb8a9d78c2abb57e45bcd9b5550736dbc6412
    step_pin "$here/wrapper_repair/plan.json" 14e6b953c59fccb835bb9c4074e69bd496c217a88583c8a642857d08ca5b6c33
    dispatch_arm "$packet"
    dispatch_source
    echo '[]' >"$work/none.json"
    proof_call "$work/streams" dispatch_trials expected "$work/source.json" "$work/none.json"
    dispatch_split "$work/streams" "$work/requests" "$work/responses" "$work/expected.json"
    proof_call "$work/cases.json" pending_faults select "$work/requests" "$work/responses"
    if [ -n "$controls" ]; then
        proof_call "$work/tmp/reply" pending_faults challenge "$work/cases.json" "$archive/traces.json" \
            "$archive/exits.json" "$reference/original.json"
        cat "$work/tmp/reply"
        return
    fi
    # The C sources in an archive are never linked. Derive the patched
    # observer and the original stop site from the two local models.
    dispatch_read "$work/original.c" "$packet/toolchain/arm-v9.4-a/armv9.c" 536870912 "$(dispatch_pin stock)"
    dispatch_read "$work/anchors.json" "$here/pending_faults/anchors.json" 65536
    jq -en --slurpfile anchors "$work/anchors.json" --slurpfile repair "$here/wrapper_repair/plan.json" \
        '$anchors[0][0] == $repair[0].edits[0][0]' >/dev/null || proof_die 'different rethrow block'
    proof_call "$work/stopped.c" pending_faults mark "$work/original.c" "$work/anchors.json"
    cp "$here/thumb_machine.c" "$work/machine.c"
    [ -z "$out" ] || step_control abi "$work/original.c" >"$work/base.h" || exit 1
    rm "$work/original.c"
    step_control abi "$model" >"$work/model.h" || exit 1
    proof_call "$work/tmp/packet" pending_faults fixed "$model" "$work/model.h" "$work/machine.c"
    dispatch_split "$work/tmp/packet" "$work/header" "$work/driver"
    jq -c --arg marked "$(proof_archive digest "$work/stopped.c")" --arg model "$(proof_archive digest "$model")" \
        --arg sites "$(dispatch_pin dispatch)" '{marked: $marked, runtime: .runtime, model: $model, sites: $sites}' \
        "$here/top_probes/abi.json" >"$work/inputs.json"
    before=$archive after=$archive
    if [ -n "$out" ]; then
        mkdir "$work_dir"
        work_dir=$(dispatch_folder "$work_dir")
        clang=$(dispatch_folder "$(dirname "$clang")")/${clang##*/}
        object=$(dispatch_folder "$(dirname "$object")")/${object##*/}
        before=$work_dir/stopped after=$work_dir/escaped
        launch=$work/stopped.c
        fault_run "$before" thumb_machine "$work/base.h" "$work/machine.c"
        launch=
        fault_run "$after" escaped "$work/header" "$work/driver"
    fi
    dispatch_read "$work/baseline.json" "$reference/original.json" 1048576 \
        "$(proof_value "$here/thumb_trials/plan.json" /profiles/original)"
    dispatch_read "$work/recipe" "$build" 16777216
    proof_call "$work/tmp/packet" pending_faults qualify "$work/cases.json" "$before/traces.json" "$after/exits.json" \
        "$work/baseline.json" "$before/build.json" "$after/repaired.json" "$work/recipe" "$work/inputs.json" \
        "$work/header" "$work/driver" "$here/DispatchPending.lean" "$work/machine.c"
    dispatch_split "$work/tmp/packet" "$work/result.json" "$work/body"
    if [ -n "$archive" ]; then
        dispatch_read "$work/old.json" "$archive/report.json" 1048576 "$(dispatch_pin pending)"
        dispatch_same "$work/old.json" "$work/result.json" 'wrong pending report'
        cmp -s "$archive/PendingCases.lean" "$work/body" || proof_die 'wrong pending report'
        echo 'Matched 23 reset paths through unmatched exceptions. No program execution.'
    else
        collect
        cp "$before/traces.json" "$before/build.json" "$after/exits.json" "$after/repaired.json" "$out/"
        cp "$work/body" "$out/PendingCases.lean"
        dispatch_pretty "$work/result.json" "$out/report.json"
        echo "$(jq .encodings "$work/result.json") $(jq .tags "$work/result.json") $(proof_archive digest "$out/report.json")"
    fi
}

case $mode in
    '') full ;;
    linked|bindings) links ;;
    reset-faults) reset_faults ;;
    *) "$mode" ;;
esac
dispatch_done
