#!/bin/sh
# Run the decoder-edge, terminal, flag, barrier and register checks, their
# Lean proofs and the reset machines. The native readers own the parsed
# sources, comparisons and reports. The digests are in dispatch_pins.json.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# shellcheck source=formal/native/reconciliation/proof_host.sh
. "$here/proof_host.sh"
# shellcheck source=formal/native/reconciliation/step_host.sh
. "$here/step_host.sh"
# shellcheck source=formal/native/reconciliation/dispatch_host.sh
. "$here/dispatch_host.sh"

usage() {
    cat <<'END'
usage: terminal_boot.sh [MODE] --packet DIR (--archive DIR | --out DIR) [OPTION]...

  (none)            run the terminal encodings from reset
  --edges           check the source and generated execution calls
  --calls           compose the thirty terminal decoders
  --retry           validate the retry traces
  --barriers        follow the DMB and DSB encodings
  --flags           follow AXFLAG, CFINV and XAFLAG
  --feature-bank    check feature wrappers and vector storage
  --feature-trials  observe feature registers and vector initialization
  --registers       check register accessors and scratch lifetimes
  --matrix          replay T16 conditions under each compiler

  --edges takes --model FILE --formals FILE. --matrix takes --condition DIR
  --profile fixed|no-fold and --native DIR for a new run. All other modes
  take --arm DIR. --feature-bank also takes --flag-archive DIR and
  --dimensions DIR.
  A new run takes, as its mode needs them: --lean-bin DIR --gmp PREFIX
  --clang FILE --jobs 1..5 --object FILE, or --objects FIXED NO_FOLD
  [STOCK] in the place of --object.
  --flags and --feature-bank also take --checked DIR. It trusts the local
  parent objects of a completed build. All other modes build every parent.
END
}
bad() { usage >&2; printf 'terminal_boot.sh: %s\n' "$*" >&2; exit 2; }
mode='' packet='' native='' condition='' profile='' arm='' model='' formals='' archive='' out='' object=''
objects=0 object0='' object1='' object2='' lean_bin='' clang=/usr/bin/clang gmp='' jobs=2 flag_archive='' dimensions=''
checked=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --matrix|--edges|--feature-trials|--feature-bank|--flags|--registers|--barriers|--calls|--retry)
            [ -z "$mode" ] || bad 'choose one mode'
            mode=${1#--}; shift; continue ;;
        --objects)
            shift
            while [ "$#" -gt 0 ]; do
                case $1 in --*) break ;; esac
                [ "$objects" -lt 3 ] && [ -n "$1" ] || bad 'supply --objects FIXED NO_FOLD and add STOCK for --registers'
                case $objects in 0) object0=$1 ;; 1) object1=$1 ;; 2) object2=$1 ;; esac
                objects=$((objects + 1))
                shift
            done
            [ "$objects" != 0 ] || bad '--objects needs a value'
            continue ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -gt 1 ] || bad "$1 needs a value"; option=$1 value=$2; shift 2 ;;
        *) bad "unexpected argument $1" ;;
    esac
    [ -n "$value" ] || bad "$option needs a value"
    case $option in
        --packet) packet=$value ;;
        --native) native=$value ;;
        --condition) condition=$value ;;
        --profile) case $value in fixed|no-fold) profile=$value ;; *) bad "unknown profile $value" ;; esac ;;
        --arm) arm=$value ;;
        --model) model=$value ;;
        --formals) formals=$value ;;
        --archive) archive=$value ;;
        --out) out=$value ;;
        --object) object=$value ;;
        --lean-bin) lean_bin=$value ;;
        --clang) clang=$value ;;
        --gmp) gmp=$value ;;
        --jobs) case $value in [1-5]) jobs=$value ;; *) bad '--jobs takes a number from 1 to 5' ;; esac ;;
        --flag-archive) flag_archive=$value ;;
        --dimensions) dimensions=$value ;;
        --checked) checked=$value ;;
        *) bad "unknown option $option" ;;
    esac
done
[ -n "$packet" ] || bad 'supply --packet'
if [ -n "$out" ] && [ -n "$archive" ]; then bad 'use one of --out and --archive'; fi
[ -n "$out$archive" ] || bad 'supply --out or --archive'
case $mode in
    flags|feature-bank) ;;
    *) [ -z "$checked" ] || bad '--checked belongs to --flags and --feature-bank' ;;
esac
need() { # NAMES VALUE...
    names=$1
    shift
    for value do [ -n "$value" ] || bad "supply $names"; done
}
if [ "$objects" != 0 ]; then
    if [ "$mode" = registers ]; then count=3; else count=2; fi
    [ "$objects" = "$count" ] || bad 'supply --objects FIXED NO_FOLD and add STOCK for --registers'
fi
case $mode in
    matrix)
        need '--condition and --profile' "$condition" "$profile"
        [ -z "$archive" ] || [ -z "$native" ] || bad 'use one of --archive or --native'
        [ -z "$out" ] || need '--native and --gmp with --out' "$native" "$gmp" ;;
    edges) need '--model and --formals' "$model" "$formals" ;;
    feature-bank) need '--arm, --flag-archive and --dimensions' "$arm" "$flag_archive" "$dimensions" ;;
    *) need --arm "$arm" ;;
esac
if [ -n "$out" ]; then
    case $mode in
        edges|calls|retry|feature-bank) need --lean-bin "$lean_bin" ;;
        barriers) need '--lean-bin --objects and --gmp' "$lean_bin" "$object0" "$gmp" ;;
        flags) need '--lean-bin --object --gmp' "$lean_bin" "$object" "$gmp" ;;
        feature-trials) need '--object --gmp' "$object" "$gmp" ;;
        registers) need '--lean-bin, --objects and --gmp' "$lean_bin" "$object0" "$gmp" ;;
        '') need '--gmp, --lean-bin and the matching --object' "$gmp" "$lean_bin" "$object" ;;
    esac
elif [ "$mode" = flags ] || [ "$mode" = feature-bank ]; then
    [ -z "$checked$lean_bin" ] || bad 'unexpected build inputs'
    [ "$mode" = feature-bank ] || [ -z "$object$gmp" ] || bad 'unexpected build inputs'
fi

dispatch_start
packet=$(dispatch_folder "$packet")
[ -z "$arm" ] || arm=$(dispatch_folder "$arm")
[ -z "$archive" ] || archive=$(dispatch_folder "$archive")
[ -z "$gmp" ] || gmp=$(dispatch_folder "$gmp")
[ -z "$checked" ] || checked=$(dispatch_folder "$checked")
[ -z "$lean_bin" ] || lean_bin=$(dispatch_folder "$lean_bin")
file_path() { printf '%s/%s\n' "$(dispatch_folder "$(dirname "$1")")" "${1##*/}"; }
if [ -n "$out" ]; then
    case $clang in */*) clang=$(file_path "$clang") ;; esac
    [ -z "$object" ] || object=$(file_path "$object")
    [ -z "$object0" ] || object0=$(file_path "$object0")
    [ -z "$object1" ] || object1=$(file_path "$object1")
    [ -z "$object2" ] || object2=$(file_path "$object2")
    dispatch_stage
fi
step_pin "$here/top_probes/abi.json" 094e9296af96fdfb11efa69fa45eb8a9d78c2abb57e45bcd9b5550736dbc6412
fixed=$arm/compiler/fixed/arm-v9.4-a/c/armv9.c
sha() { dispatch_sha "$1"; }
text_of() { jq -Rs . "$1"; }
object_digest() { # FILE SHA256 REASON
    [ -f "$1" ] || proof_die "$3"
    step_match "$1" "$2" "$3"
}
model_at() { dispatch_read "$work/model.c" "$1" 536870912 "$2"; }
# Compare one member of the archive with its rebuilt form.
member() { # NAME LIMIT FILE REASON
    dispatch_read "$work/tmp/member" "$archive/$1" "$2"
    cmp -s "$work/tmp/member" "$3" || proof_die "$4"
}

# The joined source, and the handlers and erased decoders of the calls.
sources() {
    dispatch_arm "$packet"
    dispatch_text "$work/source"
    dispatch_library "$packet" "$work/sail"
    # shellcheck disable=SC2086
    step_list $dispatch_instructions >"$work/instructions.json"
    set --
    for name in $dispatch_instructions; do set -- "$@" "$work/arm/$name"; done
    proof_call "$work/calls.json" decoder_edges sources "$work/instructions.json" \
        "$work/arm/src/interface.sail" "$work/sail/concurrency_interface/barrier.sail" "$@"
    dispatch_json '.[0]' "$work/calls.json" >"$work/handlers.json"
}
index() { proof_call "$work/index.json" decoder_edges index "$work/model.c"; }
function_at() { # C_NAME OUTPUT copies one generated definition
    range=$(jq -r --arg name "$1" '.[$name] | "\(.[0]) \(.[1])"' "$work/index.json")
    case $range in *[!0-9\ ]*|'') proof_die "missing function $1" ;; esac
    tail -c "+$((${range% *} + 1))" "$work/model.c" | head -c "$((${range#* } - ${range% *}))" >"$2"
}
functions_at() { # OUTPUT NAME...: a JSON object of generated definitions
    listing=$1
    shift
    for name do
        function_at "$name" "$work/tmp/function"
        jq -Rsc --arg name "$name" '{($name): .}' "$work/tmp/function" || exit 1
    done >"$work/tmp/functions"
    jq -cs add "$work/tmp/functions" >"$listing"
}

# The terminal decoders read the predicates and the IT state. Keep the
# expression reader of the Thumb conditions apart from these calls.
branch=decode_aarch32_instrs_B_T1enc_A_txt
execute=execute_aarch32_instrs_B_Op_A_txt
wrappers='__DefaultCond __SetThisInstrDetails'
condition_names="$wrappers __InstructionExecute __DecodeT16 ConditionHolds ConditionPassed InITBlock $branch $execute"
condition_functions() { # DIRECTORY: copy the nine functions of the model
    for name in $condition_names; do function_at "z$name" "$1/$name"; done
    echo '{}' >"$1.helpers"
    if dispatch_found 'zAArch32_CurrentCond(UNIT)' "$1/ConditionPassed"; then
        function_at zAArch32_CurrentCond "$work/tmp/getter"
        proof_call "$work/tmp/reply" control_syntax getter zAArch32_CurrentCond z__currentCond "$work/tmp/getter"
        [ "$(jq -Rs 'split("zAArch32_CurrentCond") | length' "$1/ConditionPassed")" = 2 ] ||
            proof_die 'ambiguous getter call'
        cp "$1/ConditionPassed" "$1.passed"
        sed 's/zAArch32_CurrentCond(UNIT)/z__currentCond/' "$1.passed" >"$1/ConditionPassed"
        jq -c --rawfile text "$work/tmp/getter" '.zAArch32_CurrentCond = $text' "$1.helpers" >"$work/tmp/next"
        mv "$work/tmp/next" "$1.helpers"
    fi
    if dispatch_found 'zZeros(' "$1/__DefaultCond" "$1/__SetThisInstrDetails"; then
        function_at zZeros "$work/tmp/zeros"
        proof_call "$work/tmp/reply" control_syntax zeros "$work/tmp/zeros"
        jq -c --rawfile text "$work/tmp/zeros" '.zZeros = $text' "$1.helpers" >"$work/tmp/next"
        mv "$work/tmp/next" "$1.helpers"
    fi
}
condition_values() { # DIRECTORY: write the predicate tables to DIRECTORY.values
    step_control definitions "$1" >"$1.sail" || exit 1
    step_control procedures "$1" >"$1.c" || exit 1
    proof_call "$1.values" thumb_predicates values "$1.sail" "$1.c"
}
queries() { # queries|unconditional: write queries.json
    functions_at "$work/features.json" zHaveSBExt zHaveSelfHostedTrace zHaveFeatCLRBHB zEndOfInstruction
    jq -c 'with_entries(.key |= ltrimstr("z"))' "$work/features.json" >"$work/tmp/features"
    proof_call "$work/tmp/reply" terminal_group features "$work/source" "$work/tmp/features"
    mkdir "$work/gate"
    condition_functions "$work/gate"
    for name in fetch.sail v8_base.sail instrs32.sail; do ln "$work/source" "$work/gate/$name"; done
    condition_values "$work/gate"
    # The third procedure is InITBlock.
    dispatch_json '.[2]' "$work/gate.c" >"$work/block.json"
    proof_call "$work/trace.json" thumb_predicates trace "$work/block.json"
    jq -c --slurpfile trace "$work/trace.json" \
        '[., $trace[0], {See: 0, Undefined: 1, Unpredictable: 2, ExceptionTaken: 3, SError: 4}]' \
        "$work/gate.values" >"$work/finite.json"
    proof_call "$work/queries.json" terminal_group "$1" "$work/finite.json"
}

# lean_modules PARENT.json PRIOR.json MODULES.json OUTPUT.json REASON
# Check the new modules after their parents, and the parent logs again. The
# parents may be none.json.
lean_modules() {
    if [ -n "$checked" ]; then checked_modules "$1" "$3" "$4"; return; fi
    proof_lean "$lean_bin"
    mkdir "$work/modules"
    [ "$1" = "$work/none.json" ] || dispatch_modules "$1" "$work/modules"
    dispatch_modules "$3" "$work/modules"
    proof_replay "$work/modules" "$work/proof" "$jobs"
    dispatch_logs "$work/proof" >"$work/built.json"
    dispatch_added "$work/built.json" "$2" "$3" "$4" "$5"
}
# Reuse only the local objects of a preceding trusted proof build.
checked_modules() { # PARENT.json MODULES.json OUTPUT.json
    proof_lean "$lean_bin"
    mkdir "$work/proof"
    jq -r 'keys_unsorted[]' "$1" >"$work/tmp/parents"
    while read -r name; do
        jq -j --arg name "$name" '.[$name]' "$1" | cmp -s - "$checked/$name.lean" ||
            proof_die "different parent $name"
        [ -f "$checked/$name.olean" ] || proof_die "missing parent $name"
        ln -s "$checked/$name.olean" "$work/proof/$name.olean"
    done <"$work/tmp/parents"
    dispatch_modules "$2" "$work/proof"
    echo '{}' >"$3"
    jq -r 'keys_unsorted[]' "$2" >"$work/tmp/order"
    while read -r name; do
        lean_module "$work/proof" "$name" "$work/tmp/log"
        jq -c --arg name "$name" --rawfile text "$work/tmp/log" '.[$name] = $text' "$3" >"$work/tmp/next"
        mv "$work/tmp/next" "$3"
    done <"$work/tmp/order"
}
lean_module() { # DIRECTORY NAME LOG
    for tool in lean leanchecker; do
        if [ "$tool" = lean ]; then
            set -- "$1" "$2" "$3" "$lean/lean" -j1 -s131072 -DwarningAsError=true -o "$2.olean" "$2.lean"
        else
            set -- "$1" "$2" "$3" "$lean/leanchecker" "$2"
        fi
        status=0
        (
            cd "$1"
            shift 3
            LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 PATH="$lean:$PATH" "$@"
        ) >"$work/tmp/$tool" 2>&1 </dev/null || status=$?
        if [ "$status" != 0 ] || grep -Eq 'sorryAx|ofReduceBool' "$work/tmp/$tool"; then
            echo "failed $2" >&2
            tail -c 3000 "$work/tmp/$tool" >&2
            exit 1
        fi
        [ -s "$1/$2.olean" ] || proof_die "missing object $2"
    done
    cp "$work/tmp/lean" "$3"
}

edges() {
    dispatch_read "$work/formals.json" "$formals" 2097152 "$(dispatch_pin formals)"
    model_at "$model" "$(dispatch_pin fixed)"
    sources
    proof_call "$work/observed.json" decoder_edges observe "$work/calls.json" "$work/formals.json" \
        "$work/source" "$work/model.c"
    dispatch_json '.[1]' "$work/observed.json" >"$work/short.json"
    proof_call "$work/cases" decoder_edges cases "$work/short.json"
    dispatch_read "$work/leaves" "$here/DecodeLeaves.lean" 1048576
    echo "$(jq -r '"Direct sites \([.[0][][1]] | add) \([.[0][][2]] | add)"' "$work/observed.json") erased $(
        dispatch_shown '[.[].leaf] | reduce .[] as $leaf ({}; .[$leaf] += 1)' "$work/short.json")"
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 2097152 "$(dispatch_pin edges)"
        dispatch_json .results "$work/stored" >"$work/logs.json"
    else
        jq -cn --rawfile leaves "$work/leaves" --rawfile cases "$work/cases" \
            '{DecodeLeaves: $leaves, DecodeCases: $cases}' >"$work/new.json"
        echo '{}' >"$work/none.json"
        jobs=1
        lean_modules "$work/none.json" "$work/none.json" "$work/new.json" "$work/logs.json" 'different parent reports'
    fi
    proof_call "$work/report" decoder_edges report "$work/observed.json" "$work/leaves" "$work/logs.json" \
        "$work/model.c" "$work/formals.json"
    if [ -n "$archive" ]; then
        cmp -s "$work/stored" "$work/report" || proof_die 'different execution edges'
        member DecodeCases.lean 1048576 "$work/cases" 'different execution edges'
        echo 'Matched 3,939 decoder bodies and 30 final unit reductions. No Lean execution.'
        return
    fi
    cp "$work/cases" "$work/out/DecodeCases.lean"
    cp "$work/report" "$work/out/report.json"
    dispatch_publish "$(sha "$work/report")"
}

# The modules, logs and identity of the thirty composed terminal decoders.
call_inputs() {
    compiler=$arm/compiler
    dispatch_bindings "$packet" "$arm" "$compiler/fixed/dispatch.json" "$compiler/formals/formals.json"
    dispatch_read "$work/edges.json" "$compiler/edges/report.json" 2097152 "$(dispatch_pin edges)"
    dispatch_read "$work/bound.json" "$compiler/bindings/report.json" 1048576 "$(dispatch_pin bindings)"
    dispatch_json .erased "$work/edges.json" >"$work/short.json"
    proof_call "$work/cases" decoder_edges cases "$work/short.json"
    jq -cn --rawfile leaves "$here/DecodeLeaves.lean" --rawfile cases "$work/cases" \
        '{DecodeLeaves: $leaves, DecodeCases: $cases}' >"$work/leaves.json"
    jq -cs add "$work/files.json" "$work/more.json" "$work/leaves.json" >"$work/closure.json"
    jq -cn --slurpfile base "$work/base.json" --slurpfile bound "$work/bound.json" --slurpfile cases "$work/edges.json" \
        '$base[0].outputs + $bound[0].outputs + $cases[0].results' >"$work/prior.json"
    jq -c --slurpfile leaves "$work/leaves.json" --slurpfile more "$work/more.json" --slurpfile bound "$work/bound.json" \
        --slurpfile closure "$work/closure.json" --slurpfile prior "$work/prior.json" \
        '[$leaves[0], .proof, $more[0], $bound[0].inputs.modules, $closure[0], $prior[0]]' "$work/edges.json" \
        >"$work/tmp/request"
    proof_call "$work/tmp/reply" terminal_group closure "$work/tmp/request"
    model_at "$fixed" "$(dispatch_pin fixed)"
    sources
    index
    queries queries
    module=TerminalProgram
    proof_call "$work/body" terminal_group calls "$work/short.json" "$work/formals.json" "$work/queries.json"
    jq -cn --rawfile step "$here/TerminalStep.lean" --rawfile body "$work/body" \
        '{TerminalStep: $step, TerminalProgram: $body}' >"$work/new.json"
    jq -cn --slurpfile pins "$here/dispatch_pins.json" --arg step "$(sha "$here/TerminalStep.lean")" \
        --arg program "$(sha "$work/body")" \
        '{bindings: $pins[0].bindings, edges: $pins[0].edges, step: $step, program: $program}' >"$work/meta.json"
}
# The same for the retry traces.
retry_inputs() {
    compiler=$arm/compiler
    dispatch_read "$work/base.json" "$compiler/linked/report.json" 2097152 "$(dispatch_pin linked)"
    dispatch_linked "$arm/dispatch" "$compiler/variant" "$compiler/pending" "$compiler/fixed/dispatch.json"
    dispatch_json .inputs "$work/base.json" >"$work/tmp/inputs"
    dispatch_same "$work/tmp/inputs" "$work/identity.json" 'changed linked proof'
    dispatch_read "$work/samples.json" "$compiler/terminal-boot/report.json" 1048576 "$(dispatch_pin boot)"
    model_at "$fixed" "$(dispatch_pin fixed)"
    sources
    index
    set -- zdecode_aarch32_instrs_IT_T1enc_A_txt zdecode_aarch32_instrs_B_T3enc_A_txt \
        zdecode_aarch32_instrs_MSR_i_A1enc_AS_txt
    functions_at "$work/emitted.json" "$@"
    jq -c --slurpfile emitted "$work/emitted.json" '. as $all |
        [($emitted[0] | with_entries(.key as $name | .value = $all[$name])), $emitted[0]]' "$work/handlers.json" \
        >"$work/tmp/request"
    proof_call "$work/tmp/reply" terminal_group paths "$work/tmp/request"
    queries unconditional
    dispatch_source
    dispatch_json .examples "$work/samples.json" >"$work/examples.json"
    module=RetryCases
    proof_call "$work/body" terminal_group retry "$work/source.json" "$work/examples.json"
    jq -cn --rawfile script "$here/DecodeRetry.lean" --rawfile body "$work/body" \
        '{DecodeRetry: $script, RetryCases: $body}' >"$work/new.json"
    cp "$work/files.json" "$work/closure.json"
    dispatch_json .outputs "$work/base.json" >"$work/prior.json"
    jq -cn --slurpfile pins "$here/dispatch_pins.json" --arg script "$(sha "$here/DecodeRetry.lean")" \
        --arg cases "$(sha "$work/body")" \
        '{boot: $pins[0].boot, parent: $pins[0].linked, script: $script, cases: $cases}' >"$work/meta.json"
}
# Authenticate the retry proof as the parent of a later group. Leave its
# modules in parent.json and their logs in prior.json.
verified_retry() {
    retry_inputs
    dispatch_read "$work/retry.json" "$arm/compiler/retry/report.json" 1048576 "$(dispatch_pin retry)"
    proof_value "$work/retry.json" /log >"$work/log" || proof_die 'changed parent theorem'
    proof_call "$work/tmp/reply" terminal_group retry-claims "$work/body" "$work/log"
    jq -c --rawfile log "$work/log" '.log = $log' "$work/meta.json" >"$work/tmp/meta"
    dispatch_same "$work/tmp/meta" "$work/retry.json" 'changed parent theorem'
    jq -cs add "$work/closure.json" "$work/new.json" >"$work/parent.json"
    jq -c --rawfile log "$work/log" '. + {DecodeRetry: "", RetryCases: $log}' "$work/prior.json" >"$work/tmp/prior"
    mv "$work/tmp/prior" "$work/prior.json"
    jq -en --slurpfile files "$work/parent.json" --slurpfile logs "$work/prior.json" \
        '($files[0] | keys) == ($logs[0] | keys) and ($logs[0] | length) == 89' >/dev/null ||
        proof_die 'different theorem imports'
}
proofs() {
    if [ "$mode" = calls ]; then call_inputs; else retry_inputs; fi
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 1048576 "$(dispatch_pin "$mode")"
        dispatch_json 'if has("results") then .results else {RetryCases: .log} end' "$work/stored" >"$work/extra.json"
    else
        lean_modules "$work/closure.json" "$work/prior.json" "$work/new.json" "$work/extra.json" 'different parent reports'
        if [ "$mode" = retry ]; then
            jq -e '.DecodeRetry | test("^\\s*$")' "$work/extra.json" >/dev/null || proof_die 'unexpected retry report'
        fi
    fi
    if [ "$mode" = calls ]; then
        proof_call "$work/tmp/reply" terminal_group call-claims "$work/extra.json"
        jq -c --slurpfile logs "$work/extra.json" '.results = $logs[0]' "$work/meta.json" >"$work/result.json"
    else
        proof_value "$work/extra.json" /RetryCases >"$work/log" || exit 1
        proof_call "$work/tmp/reply" terminal_group retry-claims "$work/body" "$work/log"
        jq -c --rawfile log "$work/log" '.log = $log' "$work/meta.json" >"$work/result.json"
    fi
    if [ -n "$archive" ]; then
        dispatch_same "$work/result.json" "$work/stored" 'changed terminal proof'
        member "$module.lean" 1048576 "$work/body" 'changed terminal proof'
        if [ "$mode" = calls ]; then
            echo 'Matched 30 terminal handlers and 768 predicate inputs. No Lean execution.'
        else
            echo 'Matched 30 decoder paths including 18 retries. No Lean execution.'
        fi
        return
    fi
    cp "$work/body" "$work/out/$module.lean"
    dispatch_pretty "$work/result.json" "$work/out/report.json"
    if [ "$mode" = calls ]; then dispatch_publish "Rebuilt 138 modules. $(sha "$work/out/report.json")"
    else dispatch_publish "$(sha "$work/out/report.json")"; fi
}

# Link the terminal driver with a compiled model.
terminal_machine() { # MODEL.c OBJECT DIRECTORY META.json
    mkdir "$3"
    step_control abi "$1" >"$3/thumb_abi.h" || exit 1
    proof_call "$3/terminal.c" terminal_group driver "$here/thumb_machine.c"
    dispatch_machine "$3" terminal machine "$2" "$clang" "$gmp"
    jq -cn --arg model "$(sha "$1")" --arg object "$(sha "$2")" --arg program "$(sha "$3/machine")" \
        --arg header "$(sha "$3/thumb_abi.h")" --arg driver "$(sha "$3/terminal.c")" \
        '{model: $model, object: $object, program: $program, header: $header, driver: $driver}' >"$4"
}
# Run every example from reset for each of its flag states.
terminal_runs() { # DIRECTORY EXAMPLES.json OUTPUT.json
    proof_call "$work/plan.json" terminal_group plan "$2"
    jq -r '.[] | "\(.[0])\t\(.[1]) \(.[2]) \(.[3])"' "$work/plan.json" >"$work/plan"
    # Each run adds its name, status, diagnostics and output. A record
    # separator inside a field changes the number of fields.
    : >"$work/recorded"
    printf '\036' >"$work/separator"
    count=0
    while IFS='	' read -r name row; do
        flags=0
        while [ "$flags" -lt "${row##* }" ]; do
            code=0
            # The mode and word are decimal numbers.
            # shellcheck disable=SC2086
            (cd "$1" && dispatch_timed 60 ./machine ${row% *} "$flags") </dev/null \
                >"$work/tmp/stdout" 2>"$work/tmp/stderr" || code=$?
            [ "$code" != 142 ] || proof_die "time limit in $name"
            [ "$code" = 0 ] || code=$(dispatch_signal "$code")
            printf '%s\036%s\036' "$name" "$code" >"$work/tmp/head"
            cat "$work/tmp/head" "$work/tmp/stderr" "$work/separator" "$work/tmp/stdout" "$work/separator" \
                >>"$work/recorded"
            flags=$((flags + 1))
            count=$((count + 1))
        done
    done <"$work/plan"
    dispatch_utf8 "$work/recorded"
    jq -Rsc --argjson count "$count" 'split("\u001e") |
        if length != 4 * $count + 1 or .[-1] != "" then error("unreadable output of a run") else
            range(0; 4 * $count; 4) as $i | .[$i:$i + 4] | .[1] |= tonumber end' "$work/recorded" >"$work/runs"
    jq -cs 'map(.[3])' "$work/runs" >"$work/streams.json"
    proof_call "$work/pairs.json" terminal_group parse "$work/streams.json"
    jq -cs --slurpfile pairs "$work/pairs.json" --slurpfile plan "$work/plan.json" '
        (reduce $plan[0][] as $row ({}; .[$row[0]] = [])) as $empty |
        if length != ($pairs[0] | length) then error("different number of runs") else
            [., $pairs[0]] | transpose | reduce .[] as $row ($empty; .[$row[0][0]] += [[$row[0][1], $row[0][2], $row[1]]])
        end' "$work/runs" >"$3" || exit 1
}

boot() {
    dispatch_read "$work/parent-report" "$arm/dispatch/report.json" 2097152 "$(dispatch_pin dispatch)"
    mkdir "$work/parent"
    jq -r '.modules | to_entries[] | .key + " " + .value' "$work/parent-report" >"$work/stock"
    while read -r name sum; do
        dispatch_read "$work/parent/$name.lean" "$arm/dispatch/$name.lean" 8388608 "$sum"
    done <"$work/stock"
    proof_archive modules "$work/parent" >"$work/parent.json" || exit 1
    dispatch_json .reports "$work/parent-report" >"$work/prior.json"
    [ "$(dispatch_verified "$work/parent.json" "$work/prior.json")" = 82 ] || proof_die 'wrong parent proof'
    dispatch_read "$work/step.json" "$arm/compiler/terminal/report.json" 1048576 "$(dispatch_pin calls)"
    dispatch_read "$work/leaves.json" "$arm/compiler/edges/report.json" 2097152 "$(jq -r .edges "$work/step.json")"
    model_at "$fixed" "$(dispatch_pin fixed)"
    object_pin=$(jq -er .object_sha256 "$arm/compiler/fixed/build.json") || proof_die 'wrong build'
    dispatch_arm "$packet"
    dispatch_source
    dispatch_json '.[0]' "$work/source.json" >"$work/tables.json"
    proof_call "$work/forced.json" dispatch_tables classify "$work/tables.json"
    dispatch_json .erased "$work/leaves.json" >"$work/short.json"
    proof_call "$work/examples.json" terminal_group examples "$work/source.json" "$work/short.json" "$work/forced.json"
    proof_call "$work/body" terminal_group boot "$work/source.json" "$work/examples.json"
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 1048576 "$(dispatch_pin boot)"
        proof_value "$work/stored" /log >"$work/log" || proof_die 'changed terminal boot audit'
        dispatch_json .build "$work/stored" >"$work/build.json"
        dispatch_read "$work/observed" "$archive/observed.json" 2097152
        member TerminalBoot.lean 1048576 "$work/body" 'wrong boot cases'
    else
        object_digest "$object" "$object_pin" 'supply --gmp, --lean-bin and the matching --object'
        terminal_machine "$work/model.c" "$object" "$work/build" "$work/build.json"
        terminal_runs "$work/build" "$work/examples.json" "$work/observed.json"
        proof_call "$work/totals.json" terminal_group inspect "$work/examples.json" "$work/observed.json"
        dispatch_shown . "$work/totals.json"
        dispatch_pretty "$work/observed.json" "$work/observed"
        jq -Rsc '{TerminalBoot: .}' "$work/body" >"$work/new.json"
        lean_modules "$work/parent.json" "$work/prior.json" "$work/new.json" "$work/extra.json" 'different parent results'
        proof_value "$work/extra.json" /TerminalBoot >"$work/log" || exit 1
    fi
    step_control abi "$work/model.c" >"$work/header" || exit 1
    proof_call "$work/driver" terminal_group driver "$here/thumb_machine.c"
    jq -c --arg model "$(sha "$work/model.c")" --arg object "$object_pin" --arg driver "$(sha "$work/driver")" \
        --arg header "$(sha "$work/header")" \
        '{model: $model, object: $object, driver: $driver, header: $header, program: .program}' "$work/build.json" \
        >"$work/tmp/build"
    dispatch_same "$work/build.json" "$work/tmp/build" 'wrong build'
    proof_call "$work/tmp/reply" terminal_group boot-claims "$work/body" "$work/log"
    proof_call "$work/totals.json" terminal_group inspect "$work/examples.json" "$work/observed"
    jq -cn --slurpfile pins "$here/dispatch_pins.json" --slurpfile build "$work/build.json" --rawfile log "$work/log" \
        --slurpfile examples "$work/examples.json" --slurpfile totals "$work/totals.json" \
        --arg observations "$(sha "$work/observed")" --arg module "$(sha "$work/body")" '
        {dispatch: $pins[0].dispatch, terminal: $pins[0].calls, build: $build[0], log: $log, examples: $examples[0],
         observations: $observations, module: $module, totals: $totals[0]}' >"$work/result.json"
    if [ -n "$archive" ]; then
        dispatch_same "$work/result.json" "$work/stored" 'changed terminal boot audit'
        echo 'Matched 435 reset trials and 48 selections. No program execution.'
        return
    fi
    cp "$work/observed" "$work/out/observed.json"
    cp "$work/body" "$work/out/TerminalBoot.lean"
    dispatch_pretty "$work/result.json" "$work/out/report.json"
    dispatch_publish "$(sha "$work/out/report.json")"
}

# Digest of the reset ABI, the parts of the model and its lowered barrier.
barrier_modules() {
    proof_call "$work/sail.json" barrier_group source "$work/source"
    proof_call "$work/runtime.json" barrier_group runtime "$work/sail/sail_failure.c" "$work/sail/sail.c" \
        "$work/sail/concurrency_interface/barrier.sail"
    for kind in fixed no-fold; do
        model_at "$arm/compiler/$kind/arm-v9.4-a/c/armv9.c" "$(dispatch_pin "$kind")"
        step_control abi "$work/model.c" >"$work/$kind.header" || exit 1
        if [ "$kind" = fixed ]; then side=fixed; else side=control; fi
        proof_call "$work/$kind.parts" barrier_group "$side" "$work/model.c"
    done
    proof_call "$work/tmp/reply" barrier_group paired "$work/fixed.parts" "$work/no-fold.parts"
    proof_call "$work/requests.json" barrier_group requests "$work/fixed.parts"
    proof_call "$work/parsed.json" control_syntax flat "$work/requests.json"
    proof_call "$work/emitted.json" barrier_group emit "$work/parsed.json"
    proof_call "$work/samples.json" barrier_group examples
    dispatch_source
    proof_call "$work/paths.json" terminal_group steps "$work/source.json" "$work/samples.json"
    proof_call "$work/barrier-cases" barrier_group cases "$work/paths.json"
    proof_call "$work/driver" terminal_group driver "$here/thumb_machine.c"
    jq -c --rawfile barrier "$here/Barrier.lean" --rawfile outcome "$here/BarrierOutcome.lean" \
        --rawfile cases "$work/barrier-cases" \
        '{Barrier: $barrier, BarrierOutcome: $outcome, BarrierC: .[0], BarrierCases: $cases}' "$work/emitted.json" \
        >"$work/barrier.json"
    jq -c --slurpfile modules "$work/barrier.json" '$modules[0] + {BarrierEdits: .[2]}' "$work/emitted.json" >"$work/all.json"
    jq -c --slurpfile pins "$here/dispatch_pins.json" --slurpfile sail "$work/sail.json" \
        --slurpfile runtime "$work/runtime.json" --slurpfile fixed "$work/fixed.parts" \
        --slurpfile control "$work/no-fold.parts" --arg first "$(sha "$work/fixed.header")" \
        --arg second "$(sha "$work/no-fold.header")" --arg driver "$(sha "$work/driver")" '
        {parent: $pins[0].retry, sail: $sail[0], runtime: $runtime[0], projected: .[1],
         parts: {fixed: $fixed[0], "no-fold": $control[0]}, expected: .[3],
         header: {fixed: $first, "no-fold": $second}, driver: $driver,
         model: {fixed: $pins[0].fixed, "no-fold": $pins[0]["no-fold"]},
         object: ($pins[0].objects | {fixed, "no-fold"})}' "$work/emitted.json" >"$work/bundle.json"
}
barriers() {
    verified_retry
    barrier_modules
    runs=$archive/runs
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 1048576 "$(dispatch_pin barriers)"
        mkdir "$work/members"
        dispatch_modules "$work/all.json" "$work/members"
        for name in Barrier BarrierOutcome BarrierC BarrierCases BarrierEdits; do
            member "$name.lean" 1048576 "$work/members/$name.lean" "changed module $name"
        done
        dispatch_json .logs "$work/stored" >"$work/logs.json"
        dispatch_read "$work/edits.log" "$archive/edits.log" 1048576
    else
        runs=$work/out/runs
        mkdir "$runs"
        for kind in fixed no-fold; do
            if [ "$kind" = fixed ]; then given=$object0; else given=$object1; fi
            model_at "$arm/compiler/$kind/arm-v9.4-a/c/armv9.c" "$(dispatch_pin "$kind")"
            object_digest "$given" "$(dispatch_pin "objects/$kind")" 'wrong Arm object'
            terminal_machine "$work/model.c" "$given" "$work/build-$kind" "$work/build.json"
            terminal_runs "$work/build-$kind" "$work/samples.json" "$work/data.json"
            dispatch_pretty "$work/data.json" "$runs/$kind.json"
            dispatch_pretty "$work/build.json" "$runs/$kind-build.json"
            echo "$kind $(jq '[.[] | length] | add' "$work/data.json") $(sha "$runs/$kind.json")"
        done
        lean_modules "$work/parent.json" "$work/prior.json" "$work/barrier.json" "$work/logs.json" 'changed parent '
        jq -ej .BarrierEdits "$work/all.json" >"$work/proof/BarrierEdits.lean"
        code=0
        (cd "$work/proof" && dispatch_timed 240 /usr/bin/env LEAN_PATH="$work/proof" LEAN_NUM_THREADS=1 \
            "$lean/lean" -j1 -s131072 BarrierEdits.lean) >"$work/edits.log" 2>"$work/tmp/stderr" </dev/null || code=$?
        [ "$code" = 1 ] && [ ! -s "$work/tmp/stderr" ] || proof_die 'unexpected Lean result for barrier controls'
    fi
    for kind in fixed no-fold; do
        dispatch_read "$work/$kind.build" "$runs/$kind-build.json" 65536
        dispatch_read "$work/$kind.runs" "$runs/$kind.json" 2097152
    done
    jq -c --slurpfile modules "$work/all.json" --slurpfile logs "$work/logs.json" --slurpfile fixed "$work/fixed.build" \
        --slurpfile control "$work/no-fold.build" '
        . + {modules: $modules[0], logs: $logs[0], builds: {fixed: $fixed[0], "no-fold": $control[0]}}' \
        "$work/bundle.json" >"$work/tmp/bundle"
    dispatch_read "$work/boot.json" "$arm/compiler/terminal-boot/report.json" 1048576 "$(dispatch_pin boot)"
    dispatch_read "$work/captured" "$arm/compiler/terminal-boot/observed.json" 2097152 \
        "$(jq -r .observations "$work/boot.json")"
    dispatch_json .examples "$work/boot.json" >"$work/examples.json"
    proof_call "$work/report" barrier_group report "$work/tmp/bundle" "$work/edits.log" "$work/examples.json" \
        "$work/captured" "$work/fixed.runs" "$work/no-fold.runs"
    if [ -n "$archive" ]; then
        cmp -s "$work/stored" "$work/report" || proof_die 'changed barrier evidence'
        echo 'Matched 100 barrier words, 204 proof checks, seven edits and 2,120 reset trials offline.'
        return
    fi
    dispatch_modules "$work/all.json" "$work/out"
    cp "$work/edits.log" "$work/out/edits.log"
    cp "$work/report" "$work/out/report.json"
    totals=$(dispatch_shown '.native.per_build | {total, assertions, returns, fields}' "$work/report")
    dispatch_publish "$totals $(sha "$work/report")"
}

# The two flag modules and the generated definitions behind them.
flag_code() {
    [ -s "$work/source" ] || { dispatch_arm "$packet"; dispatch_text "$work/source"; }
    proof_call "$work/tmp/reply" flag_group sail "$work/source"
    proof_call "$work/extracted.json" flag_group extract "$work/model.c"
    dispatch_json '.[0]' "$work/extracted.json" >"$work/requests.json"
    dispatch_json '.[1]' "$work/extracted.json" >"$work/definitions.json"
    proof_call "$work/parsed.json" control_syntax nested "$work/requests.json"
    proof_call "$work/written" flag_group emit "$work/parsed.json"
    jq -cn --rawfile retry "$here/FlagRetry.lean" --rawfile written "$work/written" \
        '{FlagRetry: $retry, FlagWrite: $written}' >"$work/flags.json"
}
same_modules() { # MODULES.json DIRECTORY REASON
    jq -r 'keys_unsorted[]' "$1" >"$work/tmp/order"
    while read -r name; do
        dispatch_read "$work/tmp/member" "$2/$name.lean" 1048576
        jq -j --arg name "$name" '.[$name]' "$1" | cmp -s - "$work/tmp/member" || proof_die "$3 $name"
    done <"$work/tmp/order"
}
flags() {
    verified_retry
    flag_code
    step_control abi "$work/model.c" >"$work/header" || exit 1
    proof_call "$work/driver" terminal_group driver "$here/thumb_machine.c"
    proof_call "$work/flags.c" flag_group driver "$work/driver"
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 1048576 "$(dispatch_pin flags)"
        same_modules "$work/flags.json" "$archive" 'changed module'
        dispatch_json .logs "$work/stored" >"$work/logs.json"
        dispatch_json .native "$work/stored" >"$work/native.json"
    else
        jobs=2
        lean_modules "$work/parent.json" "$work/prior.json" "$work/flags.json" "$work/logs.json" 'changed import '
        flag_trials
    fi
    count=$(dispatch_verified "$work/flags.json" "$work/logs.json")
    jq -cn --slurpfile pins "$here/dispatch_pins.json" --rawfile driver "$work/flags.c" --rawfile header "$work/header" \
        --slurpfile definitions "$work/definitions.json" --slurpfile modules "$work/flags.json" \
        --slurpfile logs "$work/logs.json" --argjson count "$count" --slurpfile native "$work/native.json" '
        {parent: $pins[0].retry, model: $pins[0].fixed, object: $pins[0].objects.fixed, driver: $driver,
         header: $header, definitions: $definitions[0], modules: $modules[0], logs: $logs[0],
         conclusions: $count, native: $native[0]}' >"$work/bundle.json"
    proof_call "$work/report" flag_group report "$work/bundle.json"
    if [ -n "$archive" ]; then
        cmp -s "$work/stored" "$work/report" || proof_die 'different flag evidence'
        echo 'Matched three A64 flag words, nine proof checks and 48 reset trials offline.'
        return
    fi
    dispatch_modules "$work/flags.json" "$work/out"
    cp "$work/report" "$work/out/report.json"
    dispatch_publish "$count $(sha "$work/report")"
}
flag_trials() {
    object_digest "$object" "$(dispatch_pin objects/fixed)" 'different Arm object'
    mkdir "$work/trial"
    cp "$work/header" "$work/trial/thumb_abi.h"
    cp "$work/flags.c" "$work/trial/"
    dispatch_machine "$work/trial" flags "$work/trial/flags" "$object" "$clang" "$gmp" -Wl,-reproducible
    proof_call "$work/schedule.json" flag_group schedule
    jq -r 'to_entries[] | "\(.key) \(.value)"' "$work/schedule.json" >"$work/schedule"
    : >"$work/rows"
    while read -r name word; do
        : >"$work/streams"
        state=0
        while [ "$state" -lt 16 ]; do
            (cd "$work/trial" && dispatch_timed 120 ./flags "$word" "$state") </dev/null \
                >"$work/tmp/stdout" 2>"$work/tmp/stderr" ||
                proof_die 'flag trial failed'
            [ ! -s "$work/tmp/stderr" ] || proof_die 'unexpected diagnostic'
            dispatch_utf8 "$work/tmp/stdout"
            text_of "$work/tmp/stdout" >>"$work/streams"
            state=$((state + 1))
        done
        jq -cs . "$work/streams" >"$work/streams.json"
        proof_call "$work/pairs.json" terminal_group parse "$work/streams.json"
        jq -c --arg name "$name" '{($name): .}' "$work/pairs.json" >>"$work/rows"
        echo "$name $(jq length "$work/pairs.json") boot trials"
    done <"$work/schedule"
    jq -cs --arg program "$(sha "$work/trial/flags")" '{program: $program, rows: add}' "$work/rows" >"$work/native.json"
}

feature_bank() {
    dispatch_arm "$packet"
    dispatch_text "$work/source"
    model_at "$fixed" "$(dispatch_pin fixed)"
    proof_call "$work/inventory.json" flag_group features "$work/source"
    proof_call "$work/tmp/reply" flag_group current "$work/source" "$work/inventory.json"
    proof_call "$work/bodies.json" flag_group storage "$work/inventory.json" "$work/model.c"
    proof_call "$work/tmp/reply" flag_group validate "$work/inventory.json" "$work/bodies.json"
    dispatch_read "$work/flag-report.json" "$flag_archive/report.json" 1048576 "$(dispatch_pin flags)"
    flag_code
    same_modules "$work/flags.json" "$flag_archive" 'changed flag input'
    proof_pinned dimensions "$dimensions" "$(jq -r .dimensions.report "$here/operand_audit/stages.json")"
    folder=$work/parent/dimensions
    jq -cn --rawfile a "$folder/ExecutionOperands.lean" --rawfile b "$folder/ExecutionDimensions.lean" \
        --rawfile c "$folder/DimensionRows.lean" \
        '{ExecutionOperands: $a, ExecutionDimensions: $b, DimensionRows: $c}' >"$work/deps.json"
    jq -en --slurpfile report "$folder/report.json" --slurpfile deps "$work/deps.json" \
        '($report[0].logs | keys) == ($deps[0] | keys)' >/dev/null || proof_die 'unexpected dimension logs'
    proof_call "$work/config" flag_group config "$work/inventory.json"
    jq -cn --rawfile bank "$here/FeatureBank.lean" --rawfile config "$work/config" \
        --rawfile dimensions "$here/FeatureDimensions.lean" \
        '{FeatureBank: $bank, FeatureConfig: $config, FeatureDimensions: $dimensions}' >"$work/bank.json"
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 1048576 "$(dispatch_pin features)"
        same_modules "$work/bank.json" "$archive" 'different feature proof'
        dispatch_json .logs "$work/stored" >"$work/logs.json"
    else
        jobs=2
        cp "$work/flags.json" "$work/own-flags.json"
        verified_retry
        jq -cs add "$work/own-flags.json" "$work/deps.json" "$work/bank.json" >"$work/later.json"
        lean_modules "$work/parent.json" "$work/prior.json" "$work/later.json" "$work/all-logs.json" 'changed import '
        jq -cn --slurpfile flags "$work/flag-report.json" --slurpfile dimensions "$folder/report.json" \
            '$flags[0].logs + $dimensions[0].logs' >"$work/known.json"
        dispatch_added "$work/all-logs.json" "$work/known.json" "$work/bank.json" "$work/logs.json" \
            'parent build changed '
    fi
    count=$(dispatch_verified "$work/bank.json" "$work/logs.json")
    jq -cn --slurpfile pins "$here/dispatch_pins.json" --slurpfile stages "$here/operand_audit/stages.json" \
        --slurpfile dimensions "$folder/report.json" --slurpfile flags "$work/flag-report.json" \
        --slurpfile flag_modules "$work/flags.json" --slurpfile definitions "$work/definitions.json" \
        --slurpfile modules "$work/bank.json" --slurpfile logs "$work/logs.json" --argjson count "$count" '
        {parent: $pins[0].flags, dimensions: $stages[0].dimensions.report, model: $pins[0].fixed,
         dimension_model: $dimensions[0].model, flags: $flags[0], flag_modules: $flag_modules[0],
         definitions: $definitions[0], modules: $modules[0], logs: $logs[0], conclusions: $count}' >"$work/bundle.json"
    proof_call "$work/report" flag_group feature-report "$work/bundle.json" "$work/inventory.json" "$work/bodies.json"
    if [ -n "$archive" ]; then
        cmp -s "$work/stored" "$work/report" || proof_die 'changed feature records'
        echo 'Matched 258 feature slots, 168 wrappers, 21 proof checks and 955 edits offline.'
        return
    fi
    dispatch_modules "$work/bank.json" "$work/out"
    cp "$work/report" "$work/out/report.json"
    dispatch_publish "$count $(sha "$work/report")"
}

feature_trials() {
    dispatch_arm "$packet"
    model_at "$fixed" "$(dispatch_pin fixed)"
    proof_call "$work/setup" flag_group interface "$work/arm/src/v8_base.sail" "$work/arm/src/reset.sail" \
        "$work/model.c" "$here/feature_vector.c"
    dispatch_split "$work/setup" "$work/inventory.json" "$work/features.c"
    proof_call "$work/inputs.bin" flag_group samples "$work/inventory.json"
    if [ -n "$archive" ]; then
        dispatch_read "$work/previous.json" "$archive/report.json" 1048576 "$(dispatch_pin feature-trials)"
        dispatch_read "$work/observed.bin" "$archive/observed.bin" 1048576
        program=$(jq -r .program "$work/previous.json")
    else
        object_digest "$object" "$(dispatch_pin objects/fixed)" 'wrong Arm object'
        mkdir "$work/trial"
        cp "$work/features.c" "$work/trial/"
        dispatch_machine "$work/trial" features "$work/trial/features" "$object" "$clang" "$gmp" -Wl,-reproducible
        (cd "$work/trial" && dispatch_timed 120 ./features) <"$work/inputs.bin" >"$work/observed.bin" 2>"$work/tmp/stderr" ||
            proof_die 'feature trial failed'
        [ ! -s "$work/tmp/stderr" ] || proof_die 'unexpected native diagnostics'
        program=$(sha "$work/trial/features")
    fi
    jq -cn --slurpfile pins "$here/dispatch_pins.json" --arg program "$program" \
        '{model: $pins[0].fixed, object: $pins[0].objects.fixed, program: $program}' >"$work/meta.json"
    proof_call "$work/report.json" flag_group vector-report "$work/meta.json" "$work/inventory.json" \
        "$work/features.c" "$work/observed.bin"
    for name in features.c observed.bin inputs.bin report.json; do
        if [ -n "$archive" ]; then member "$name" 1048576 "$work/$name" "changed $name"
        else cp "$work/$name" "$work/out/$name"; fi
    done
    lookups=$(dispatch_shown .lookups "$work/report.json")
    set -- "Matched 1,040 feature assignments and two default states. $lookups $(sha "$work/report.json")"
    if [ -n "$archive" ]; then
        echo "$1"
    else
        mkdir -p "$(dirname "$out")"
        dispatch_publish "$1"
    fi
}

registers() {
    dispatch_arm "$packet"
    dispatch_text "$work/source"
    proof_call "$work/fields.json" register_fields source "$work/source"
    dispatch_library "$packet" "$work/sail"
    dispatch_read "$work/sail.c" "$work/sail/sail.c" 1048576 "$(dispatch_pin shift-base)"
    proof_call "$work/runtime" register_fields runtime "$work/sail.c"
    echo '{"models": {}, "controls": {}}' >"$work/bundle.json"
    for kind in fixed no-fold stock; do
        path=$arm/compiler/$kind/arm-v9.4-a/c/armv9.c side=fixed
        case $kind in stock) path=$packet/toolchain/arm-v9.4-a/armv9.c ;; no-fold) side=control ;; esac
        model_at "$path" "$(dispatch_pin "$kind")"
        proof_call "$work/scanned.json" register_fields "$side" "$work/model.c" "$work/fields.json"
        dispatch_json '.[0]' "$work/scanned.json" >"$work/$kind.layout"
        jq -c --arg kind "$kind" --slurpfile row "$work/scanned.json" \
            '.models[$kind] = $row[0][1] | .controls[$kind] = $row[0][2]' "$work/bundle.json" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/bundle.json"
        echo "$kind $(dispatch_shown '.[1].widths' "$work/scanned.json") $(
            dispatch_shown '.[1].lifecycle.scratch' "$work/scanned.json")"
    done
    proof_call "$work/tmp/reply" register_fields compare "$work/fixed.layout" "$work/no-fold.layout" "$work/stock.layout"
    proof_call "$work/table" register_fields table "$work/no-fold.layout"
    echo '{}' >"$work/new.json"
    for name in RegisterSequence RegisterRoundTrip RegisterLifetime RegisterCell RegisterSlice RegisterAccess RegisterTable; do
        path=$here/$name.lean
        [ "$name" != RegisterTable ] || path=$work/table
        dispatch_read "$work/tmp/module" "$path" 33554432
        jq -c --arg name "$name" --rawfile text "$work/tmp/module" '.[$name] = $text' "$work/new.json" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/new.json"
    done
    dispatch_read "$work/harness" "$here/register_fields/register_trial.c.in" 1048576
    if [ -n "$archive" ]; then
        dispatch_read "$work/stored" "$archive/report.json" 8388608 "$(dispatch_pin registers)"
        dispatch_json .logs "$work/stored" >"$work/logs.json"
        same_modules "$work/new.json" "$archive" 'changed theorem input'
    fi
    echo '{}' >"$work/native.json"
    for kind in fixed no-fold stock; do
        pin=$(dispatch_pin "objects/$kind")
        if [ -n "$archive" ]; then
            jq -c --arg kind "$kind" '.native[$kind] | {object, program}' "$work/stored" >"$work/meta.json"
            dispatch_read "$work/observed" "$archive/$kind.bin" 8388608
        else
            case $kind in fixed) given=$object0 ;; no-fold) given=$object1 ;; *) given=$object2 ;; esac
            register_trial
        fi
        printf '%s' "$pin" >"$work/tmp/pin"
        proof_call "$work/tmp/native" register_fields observed "$work/$kind.layout" "$work/harness" "$work/observed" \
            "$work/meta.json" "$work/tmp/pin"
        jq -c --arg kind "$kind" --slurpfile row "$work/tmp/native" '.[$kind] = $row[0]' "$work/native.json" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/native.json"
        if [ -n "$out" ]; then
            cp "$work/observed" "$work/out/$kind.bin"
            echo "$kind $(jq .trials "$work/tmp/native") matched"
        fi
    done
    if [ -n "$out" ]; then
        echo '{}' >"$work/none.json"
        lean_modules "$work/none.json" "$work/none.json" "$work/new.json" "$work/logs.json" 'different parent reports'
    fi
    checks=$(dispatch_verified "$work/new.json" "$work/logs.json")
    jq -c --rawfile runtime "$work/runtime" --slurpfile native "$work/native.json" --slurpfile modules "$work/new.json" \
        --slurpfile logs "$work/logs.json" --argjson checks "$checks" '
        . + {runtime: $runtime, native: $native[0], modules: $modules[0], logs: $logs[0], proof_checks: $checks}' \
        "$work/bundle.json" >"$work/tmp/bundle"
    proof_call "$work/report" register_fields report "$work/tmp/bundle"
    if [ -n "$archive" ]; then
        cmp -s "$work/stored" "$work/report" || proof_die 'changed register evidence'
        echo 'Matched 1,959 distinct helpers, 659,094 native calls and 23 proof checks offline.'
        return
    fi
    dispatch_modules "$work/new.json" "$work/out"
    cp "$work/report" "$work/out/report.json"
    controls=$(dispatch_shown .controls "$work/bundle.json")
    dispatch_publish "$controls register report $(sha "$work/report")"
}
register_trial() {
    object_digest "$given" "$pin" 'wrong register object'
    folder=$work/trial-$kind
    mkdir "$folder"
    proof_call "$folder/fields.c" register_fields driver "$work/$kind.layout" "$work/harness"
    dispatch_machine "$folder" fields fields "$given" "$clang" "$gmp"
    object_digest "$given" "$pin" 'register object changed during the link'
    proof_call "$work/inputs" register_fields inputs "$work/$kind.layout"
    (cd "$folder" && dispatch_timed 120 ./fields) <"$work/inputs" >"$work/observed" 2>"$work/tmp/stderr" ||
        proof_die 'register trial failed'
    [ ! -s "$work/tmp/stderr" ] || proof_die 'unexpected register diagnostics'
    jq -cn --arg object "$pin" --arg program "$(sha "$folder/fields")" '{object: $object, program: $program}' \
        >"$work/meta.json"
}

# Read both open trees before the finite native comparisons.
matrix() {
    condition=$(dispatch_folder "$condition")
    root=$archive folder=$archive/condition
    if [ -z "$archive" ]; then root=$(dispatch_folder "$native") folder=$work/out; fi
    dispatch_read "$work/build.json" "$root/build.json" 16777216
    dispatch_json .inputs "$work/build.json" >"$work/inputs.json"
    pin=$(jq -r '."armv9.c"' "$work/inputs.json")
    dispatch_read "$work/previous.json" "$packet/native/continuous/build.json" 16777216
    proof_call "$work/tmp/reply" compiler_views prepare "$profile" "$pin" "$work/previous.json" "$work/inputs.json"
    path=$root/arm-v9.4-a/c/armv9.c
    [ -n "$archive" ] || path=$root/native/armv9.c
    step_pin "$path" "$pin" "$work/model.c"
    # The earlier audit with its readers, bindings and observations.
    plan=$here/step_control/condition.json
    dispatch_read "$work/saved.json" "$condition/report.json" 4194304 "$(dispatch_pin condition)"
    dispatch_json .files "$work/saved.json" >"$work/recorded.json"
    proof_call "$work/tmp/reply" wrapper_records dispatch "$condition" "$here" "$here/wrapper_records/readers.json" \
        "$work/recorded.json"
    observed=$(proof_value "$plan" /observations)
    step_pin "$here/thumb_condition.c" "$(jq -r '."thumb_condition.c"' "$work/recorded.json")"
    step_pin "$condition/bindings.json" "$(jq -r '."bindings.json"' "$work/recorded.json")" "$work/prior-bindings"
    step_pin "$condition/observations.txt" "$observed" "$work/prior-rows"
    mkdir "$work/gate"
    for name in fetch.sail v8_base.sail instrs32.sail; do
        step_pin "$packet/inputs/new/arm-v9.4-a/src/$name" "$(proof_value "$plan" "/sources/$name")" "$work/gate/$name"
    done
    index
    condition_functions "$work/gate"
    condition_values "$work/gate"
    [ ! -e "$work/gate.passed" ] || cp "$work/gate.passed" "$work/gate/ConditionPassed.model"
    trees
    proof_call "$work/links.json" thumb_predicates links "$work/links.tree"
    proof_call "$work/clauses.json" dispatch_clauses group T16 src/instrs32.sail "$work/gate/instrs32.sail"
    proof_call "$work/unit.json" dispatch_decode unit T16 "$work/gate/__DecodeT16"
    jq -cn --slurpfile rows "$work/clauses.json" --slurpfile unit "$work/unit.json" '[$rows[0], $unit[0][0]]' \
        >"$work/tmp/request"
    proof_call "$work/fields.json" thumb_predicates dispatch "$work/tmp/request"
    step_control certificate "$work/gate.values" "$work/prior-rows" >"$work/certificate" || exit 1
    echo '{}' >"$work/functions.json"
    for name in $condition_names; do
        path=$work/gate/$name
        [ "$name" != ConditionPassed ] || [ ! -e "$path.model" ] || path=$path.model
        jq -c --arg name "$name" --rawfile text "$path" '.[$name] = $text' "$work/functions.json" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/functions.json"
    done
    jq -cn --slurpfile c "$work/functions.json" --slurpfile helpers "$work/gate.helpers" --slurpfile trees "$work/trees.json" \
        --slurpfile links "$work/links.json" --slurpfile tables "$work/gate.values" --slurpfile fields "$work/fields.json" \
        --rawfile certificate "$work/certificate" '
        {c: $c[0], helpers: $helpers[0], source: $trees[0].source, emitted: $trees[0].emitted, links: $links[0],
         selection: {tables: $tables[0], dispatch: $fields[0]}, certificate: $certificate}' >"$work/actual.json"
    step_control abi "$work/model.c" >"$work/header" || exit 1
    if [ -n "$archive" ]; then
        jq -c --rawfile abi "$work/header" '.abi = $abi' "$work/actual.json" >"$work/tmp/next"
        step_pin "$folder/report.json" "$(dispatch_pin "matrices/$profile")" "$work/expected"
    else
        observe
        jq -c --slurpfile runtime "$work/record.json" '.runtime = $runtime[0]' "$work/actual.json" >"$work/tmp/next"
        printf null >"$work/expected"
    fi
    mv "$work/tmp/next" "$work/actual.json"
    step_pin "$folder/observations.txt" "$observed" "$work/rows"
    dispatch_read "$work/recorded-header" "$folder/thumb_abi.h" 1048576
    proof_call "$work/result.json" wrapper_records matrix "$profile" "$work/saved.json" "$work/prior-bindings" \
        "$work/actual.json" "$work/build.json" "$work/rows" "$work/recorded-header" "$work/model.c" "$work/expected"
    text="$profile matched all 224 condition rows and both predicate tables."
    if [ -n "$archive" ]; then
        echo "$text $(sha "$folder/report.json")"
        return
    fi
    step_control pretty "$work/result.json" >"$folder/report.json" || exit 1
    mkdir -p "$(dirname "$out")"
    dispatch_publish "$text $(sha "$folder/report.json")"
}
# The statement trees of both setup wrappers in each language, and the
# instruction wrapper whose fetches are linked. The stock build without
# constant folding keeps its zero and undefined constructors.
trees() {
    : >"$work/requests"
    for name in $wrappers; do
        step_control source "$work/gate/fetch.sail" "$name" >"$work/tmp/definition" || exit 1
        jq -Rsc --arg name "$name" '["lower", "sail", $name, .]' "$work/tmp/definition" >>"$work/requests"
    done
    for name in $wrappers __InstructionExecute; do
        jq -Rsc --arg name "$name" '["lower", "unfolded", $name, .]' "$work/gate/$name" >>"$work/requests"
    done
    jq -cs . "$work/requests" >"$work/requests.json"
    step_control batch "$work/requests.json" >"$work/answers.json" || exit 1
    jq -c 'map(select(.[0] | not) | .[1])' "$work/answers.json" >"$work/tmp/refused"
    if [ "$(cat "$work/tmp/refused")" != '[]' ]; then
        jq -r '.[0]' "$work/tmp/refused" >"$work/tmp/refusal"
        proof_told "$work/tmp/refusal"
        exit 1
    fi
    # shellcheck disable=SC2086
    step_list $wrappers >"$work/tmp/names"
    jq -c --slurpfile names "$work/tmp/names" 'map(.[1][0]) as $trees |
        {source: ([$names[0], $trees[0:2]] | transpose | map({(.[0]): .[1]}) | add),
         emitted: ([$names[0], $trees[2:4]] | transpose | map({(.[0]): .[1]}) | add)}' "$work/answers.json" >"$work/trees.json"
    dispatch_json '.[4][1][0]' "$work/answers.json" >"$work/links.tree"
}
# Reset a new process for every condition and flag state.
observe() {
    for prototype in 'bool zConditionPassed(unit);' 'bool zConditionHolds(uint64_t);'; do
        grep -Fqx "$prototype" "$work/model.c" || proof_die 'condition prototype'
    done
    cp "$work/header" "$work/out/thumb_abi.h"
    mkdir "$work/trial"
    cp "$work/header" "$work/trial/thumb_abi.h"
    cp "$here/thumb_condition.c" "$work/trial/"
    cp -R "$root/native/lib" "$work/trial/lib"
    cp "$root/native/armv9.o" "$work/trial/model.o"
    dispatch_machine "$work/trial" thumb_condition observe "$work/trial/model.o" "$clang" "$gmp"
    condition_code=0
    while [ "$condition_code" -lt 14 ]; do
        state=0
        while [ "$state" -lt 16 ]; do
            (cd "$work/trial" && dispatch_timed 60 ./observe "$state" "$((0xd001 + 256 * condition_code))") \
                </dev/null >>"$work/out/observations.txt" 2>"$work/tmp/stderr" || proof_die 'reset failed'
            [ ! -s "$work/tmp/stderr" ] || proof_die 'reset failed'
            state=$((state + 1))
        done
        condition_code=$((condition_code + 1))
    done
    version=$(dispatch_compiler "$clang")
    jq -c --arg model "$(sha "$work/model.c")" --arg object "$(sha "$work/trial/model.o")" \
        --arg compiler "$version" \
        '{model: $model, object: $object, trusted_cached_object: true, runtime: .runtime, compiler: $compiler}' \
        "$here/top_probes/abi.json" >"$work/record.json"
}

case $mode in
    '') boot ;;
    calls|retry) proofs ;;
    feature-bank) feature_bank ;;
    feature-trials) feature_trials ;;
    *) "$mode" ;;
esac
dispatch_done
