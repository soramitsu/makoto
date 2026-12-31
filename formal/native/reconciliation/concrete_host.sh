# Clang, Sail and Lean for the concrete drivers. Source this file with
# `here` set to the reconciliation directory. It loads integrated_host.sh
# and makes the private directory $work. Every selection, comparison and
# report byte comes from a Makoto reader.
#
#   concrete_model PACKET ARM           policy source in $stage
#   concrete_rows KEYS PROGRAMS OUT     signatures and programs of the keys
#   concrete_trace MODE ROWS OUT        a C driver for these programs
#   concrete_replayed PACKET ARM EFFECTS
#   concrete_supplemented PACKET ARM    generate the programs of a replay
#   concrete_plugin OUT                 the Sail target
#   concrete_launch FOLDER PROGRAM INPUT OUT [ARGUMENT]
#                                       run a program, its status in `code`
#   concrete_link GMP DRIVER NAME       link a driver, print its path
#   concrete_ram GMP DRIVER INPUTS PLAIN TARGETS OUT
#                                       record the memory of rts.c
#   concrete_stage PACKET SWITCH Z3 DIR a Sail source tree
#   concrete_compare DIR MEMO TARGET    compile the target and run Sail
#   concrete_calls PACKET ARM PLAIN TARGETS CODE COUNTS
#   concrete_types PACKET SWITCH Z3 DIR OUT
#                                       the declarations Sail must refuse
#   concrete_runner SOURCES ORDER RUNNER OUT INPUT...
#                                       run a Lean program on the inputs
#   concrete_seal PIN REPORT PLAN CLAIMS SOURCES
#                                       prove the modules and publish

# shellcheck source=integrated_host.sh
. "$here/integrated_host.sh"
# shellcheck source=answer_host.sh
. "$here/answer_host.sh"
stage=$work/stage

concrete_programs=95f2528c87763a910a3fb76a1e8454ae492035e16355665ef9de5b74bc87ddfc
concrete_formals=f3f52f06500eb168b6cc2e31ec5df6b671e513f16dbfb575c6c8eca1dea4f4ea
concrete_prior=6884375d44a0f2890bae04affa45d31a18135c34870170f85c7127ba31560c36
concrete_memo=8df4081ba96376c43134b114a7921c502ab3679dba95550098e83a8564c0c7af

# concrete_zero FILE HEAD TAIL separates two texts at the first NUL.
concrete_zero() {
    LC_ALL=C tr '\000\012' '\012\000' <"$1" >"$work/tmp/turned"
    LC_ALL=C head -n 1 "$work/tmp/turned" | LC_ALL=C tr -d '\012' | LC_ALL=C tr '\000' '\012' >"$2"
    LC_ALL=C tail -n +2 "$work/tmp/turned" | LC_ALL=C tr '\000\012' '\012\000' >"$3"
    rm "$work/tmp/turned"
}

# concrete_link and the RAM observer need the object that joint_verify put
# in $stage. The declarations before the first instruction are types.c.
concrete_model() {
    mkdir "$stage"
    joint_stage policy "$1" "$2" "$stage"
    place=$(LC_ALL=C awk '{ i = index($0, "unit zexecute_"); if (i) { print n+i-1; exit } n += length($0)+1 }' \
        "$stage/armv9.c")
    [ -n "$place" ] || proof_die 'subsection not found'
    head -c "$place" "$stage/armv9.c" >"$stage/types.c"
}

concrete_signatures() { take "$1/compiler/execution-formals/signatures.json" "$2" 33554432 "$concrete_formals"; }

# A key without a program is an error unless the fourth argument is given.
concrete_rows() {
    jq -acS --slurpfile p "$2" --slurpfile s "$work/signatures.json" --arg any "${4:-}" \
        '$p[0] as $p|$s[0] as $s|[.[]|. as $k|if ($s|has($k)) and ($any!="" or ($p|has($k)))
            then [$k,$s[$k],$p[$k]//[]] else error("no program for "+$k) end]' "$1" >"$3" 2>"$work/reason" ||
        proof_die "$(cat "$work/reason")"
}

concrete_trace() {
    proof_call "$3" concrete_abi "$1" "$stage/armv9.c" "$stage/source.sail" "$2" "$here/concrete_trace.c"
}

# concrete_requests MODE ROWS OUT
concrete_requests() {
    proof_call "$3" concrete_abi "$1" "$2"
    [ "$(($(wc -c <"$3")))" = "$(($(jq length "$2")*4*35*8))" ] || proof_die 'wrong direct ABI request count'
}

# The drivers of the main replay for $work/keys.json, with the helper list
# and the requests in $data.
concrete_replayed() {
    concrete_model "$1" "$2"
    take "$3/values/targets.json" "$work/programs.json" 67108864 "$concrete_programs"
    concrete_signatures "$2" "$work/signatures.json"
    concrete_rows "$work/keys.json" "$work/programs.json" "$work/rows.json"
    concrete_trace direct "$work/rows.json" "$work/direct.c"
    concrete_trace observer "$work/rows.json" "$work/tmp/both"
    concrete_zero "$work/tmp/both" "$data/helpers.txt" "$work/probes.c"
    [ "$(awk 'END { print NR }' "$data/helpers.txt")" = 432 ] || proof_die 'helper inventory'
    concrete_requests projection "$work/rows.json" "$data/cases.bin"
    proof_call "$work/projection" concrete_abi bank-schema "$stage/types.c" "$stage/source.sail"
    jq -acS . "$here/initial_bank/modes.json" >"$work/modes.json"
    proof_call "$work/tmp/seed" initial_bank driver "$work/direct.c" "$stage/types.c" "$stage/source.sail" \
        "$work/projection" "$work/modes.json"
    proof_split "$work/tmp/seed" "$work/tmp/selected" "$work/seed.c"
}

# The driver and requests of the supplement for $work/keys.json and
# $work/programs.json.
concrete_supplemented() {
    concrete_model "$1" "$2"
    concrete_signatures "$2" "$work/signatures.json"
    [ "$(sha "$work/programs.json")" = "$concrete_programs" ] || proof_die 'different bytes for programs.json'
    concrete_rows "$work/keys.json" "$work/programs.json" "$work/rows.json" any
    concrete_trace direct-fpsr "$work/rows.json" "$work/driver.c"
    concrete_requests supplement "$work/rows.json" "$data/cases.bin"
}

concrete_plugin() {
    proof_call "$1" concrete_events plugin "$here/concrete_sail.ml" "$here/concrete_bank.ml"
}

# concrete_run FOLDER PROGRAM OUT INPUT [ARGUMENT]
# Diagnostics are in $work/tmp/stderr. A signal has a negative status.
concrete_run() {
    launch_place=$1
    launch_program=$2
    launch_output=$3
    launch_input=$4
    shift 4
    concrete_launch "$launch_place" "$launch_program" "$launch_input" "$launch_output" "$@"
    [ "$code" = 0 ] || ended "exit status $code"
}

# An observed result that is wrong. A driver stops here. runtime_replay.sh
# also runs wrong bodies and gives these refusals a status of their own. Use
# them only for the result itself, never for a step that did not take place.
#   noticed REASON          the result differs from the expected one
#   ended REASON            the program ended with the status in `code`
#   unchanged A B REASON    the two files have to be equal
noticed() { proof_die "$1"; }
ended() { proof_die "$1"; }
unchanged() {
    answer=0
    cmp -s "$1" "$2" || answer=$?
    case $answer in
        0) ;;
        1) noticed "$3" ;;
        *) proof_die "cannot compare ${1##*/}" ;;
    esac
}

# Run a program with its input on a pipe. A signal is a negative status. A
# program that did not start and an output that was not stored stop the
# driver, because they say nothing about the program.
concrete_seconds=900
concrete_launch() {
    launch_place=$1
    launch_program=$2
    launch_input=$3
    launch_output=$4
    shift 4
    [ -r "$launch_input" ] || proof_die "bad input ${launch_input##*/}"
    rm -f "$work/tmp/ended"
    # The shell reports a signal with a process number. That is no output of
    # the program. A second process stores the output, so a full disk cannot
    # look like a short answer.
    {
        {
            code=0
            # shellcheck disable=SC2002
            cat "$launch_input" | (
                # With errexit, macOS sh gives a missing program status 1.
                set +e
                cd "$launch_place" && ulimit -t "$concrete_seconds" || exit 126
                exec "$launch_program" "$@"
            ) 2>"$work/tmp/stderr" || code=$?
            echo "$code" >"$work/tmp/ended"
        } | cat >"$launch_output"
    } 2>/dev/null || proof_die "the output of ${launch_program##*/} was not stored"
    [ -s "$work/tmp/ended" ] || proof_die "the status of ${launch_program##*/} was not stored"
    code=$(cat "$work/tmp/ended")
    case $code in
        126|127) proof_die "${launch_program##*/} did not start $(head -c 300 "$work/tmp/stderr")" ;;
    esac
    [ "$code" -le 128 ] || code=$((128-code))
}

concrete_link() {
    mkdir -p "$work/links" && mkdir "$work/links/$3" || return 1
    joint_link policy "$1" "$2" "$stage" "$work/links/$3"
}

# concrete_observer OUT: the RAM recorder for the pinned rts.c.
concrete_observer() {
    same "$(sha "$stage/lib/rts.c")" "$(proof_value "$(joint_profile policy)" /runtime/rts.c)" ||
        proof_die 'RAM source'
    proof_call "$1" ram_trials instrument "$stage/lib/rts.c" "$here/ram_trials/Observer.c.in"
}

# Link the unmodified policy object and driver. Only rts.c changes.
concrete_ram() {
    same "$(sha "$stage/armv9.c")" "$(joint_pin policy model)" && joint_library "$stage/lib" "$stage" ||
        proof_die 'wrong RAM model'
    [ "$(LC_ALL=C awk -v a='out("%d %lld ",target,input[2]);' -v b='        if(fflush(stream)) return 13;' '
        last && index($0,b)==1 { n++ }
        { i = index($0,a); last = i && i+length(a)-1==length($0) }
        END { print n+0 }' "$2")" = 1 ] || proof_die 'unrecognized child boundary'
    folder=$work/links/memory
    mkdir -p "$folder"
    cp "$stage"/lib/* "$stage/armv9.o" "$folder/"
    concrete_observer "$folder/rts.c"
    cp "$2" "$folder/trial.c"
    program=$(joint_link_trial "$folder" "$1" trial) || exit 1
    feed "$3" "$folder" 900 "$program" memory.log >"$work/tmp/memory" 2>"$work/reason" ||
        proof_die 'RAM observer failed'
    [ ! -s "$work/reason" ] || proof_die "RAM diagnostics $(head -c 200 "$work/reason")"
    cmp -s "$folder/memory.log" "$4" || proof_die 'RAM observer changed endpoint'
    printf %s "$5" >"$work/tmp/targets"
    proof_call "$6" ram_trials gather "$3" "$4" "$work/tmp/memory" "$work/tmp/targets"
    rm -rf "$folder" "$work/tmp/memory"
}

# Stage authenticated sources and the library for one Sail process.
concrete_stage() {
    mkdir "$4/arm-v9.4-a"
    proof_call "$4/arm.json" arm_sources stage new "$1/inputs/new/arm-v9.4-a" "$4/arm-v9.4-a"
    proof_reader sail_library
    SAIL_LIBRARY=$reader sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$4/lib" >/dev/null && [ -d "$4/lib" ] ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    solver=$(realpath "$3") && [ -f "$solver" ] || proof_die 'missing Z3'
    ln -s "$solver" "$4/z3"
    switch=$(CDPATH='' cd -- "$2" && pwd -P) || exit 1
    version=$(concrete_sail "$4" "$switch" sail -version) || exit 1
    case $version in 'Sail 0.19.0'*) ;; *) proof_die 'unexpected Sail version' ;; esac
}

# concrete_sail DIR SWITCH COMMAND...
concrete_sail() (
    cd "$1/arm-v9.4-a" || exit 1
    export SAIL_DIR="$1" SAIL_PLUGIN_DIR="$2/share/libsail/plugins" PATH="$1:$2/bin:$PATH" LC_ALL=C
    shift 2
    "$@"
)

# The caller puts TARGET and its inputs in the tree.
concrete_compare() {
    root=$1/arm-v9.4-a
    parent_folder=$root
    while :; do
        [ ! -e "$parent_folder/sail_config.json" ] || proof_die 'implicit config'
        [ "$parent_folder" != / ] || break
        parent_folder=$(dirname "$parent_folder")
    done
    [ -z "$2" ] || take "$2" "$root/z3_problems" 8388608 "$concrete_memo"
    concrete_sail "$1" "$switch" ocamlfind ocamlopt -package libsail -shared -o compare.cmxs "$3" &&
        [ -s "$root/compare.cmxs" ] || proof_die 'Sail target compilation failed'
    recipe=$(proof_value "$1/arm.json" /commands/1)
    proof_call "$work/tmp/recipe" arm_sources recipe fixed "$recipe"
    # Keep the sources between the options and the output of the recipe.
    set -f
    # shellcheck disable=SC2046
    set -- "$1" $(tr -s ' ' '\n' <"$work/tmp/recipe" | sed '/^$/d' | sed '1,8d;$d' | sed '$d')
    set +f
    folder=$1
    shift
    concrete_sail "$folder" "$switch" sail --plugin ./compare.cmxs -memo_z3 -concrete "$@" \
        >"$folder/sail.log" 2>&1 || {
        echo 'Sail failed' >&2
        proof_die "$(tail -c 1600 "$folder/sail.log")"
    }
}

concrete_calls() {
    arm=$1/inputs/new/arm-v9.4-a
    proof_call "$work/tmp/arm.json" arm_sources inspect new "$arm"
    concrete_signatures "$2" "$work/tmp/formals.json"
    jq -acS --argjson n "$4" --slurpfile a "$work/tmp/arm.json" \
        '[$n,([.[]|{key:.name,value:.}]|from_entries),[$a[0].inputs[][0]]]' \
        "$work/tmp/formals.json" >"$work/tmp/calls.json"
    set -- "$3" "$5" "$6" "$arm"
    mkdir "$work/tmp/arm"
    jq -r '.inputs[]|"\(.[1]) \(.[0])"' "$work/tmp/arm.json" >"$work/tmp/pins"
    source_count=0
    while read -r pin name; do
        source_count=$((source_count+1))
        copy=$(printf '%s/%03d' "$work/tmp/arm" "$source_count")
        take "$4/$name" "$copy" 12582912 "$pin"
    done <"$work/tmp/pins"
    proof_call "$work/tmp/typed" typed_calls calls "$work/tmp/calls.json" "$1" "$work/tmp/arm"/*
    proof_split "$work/tmp/typed" "$3" "$2"
    rm -r "$work/tmp/arm" "$work/tmp/typed"
}

# concrete_variants DIR MODE...: change one declaration of DIR/calls.sail
# in each other file.
concrete_variants() {
    folder=$1
    shift
    for mode in "$@"; do
        name=$mode
        [ "$mode" != supplement ] || name=vector-length
        proof_call "$folder/$name.sail" typed_calls "$mode" "$folder/calls.sail"
    done
}

# concrete_check NAME: the status of Sail is in `code` and its message
# without colours in $work/tmp/message.
concrete_check() {
    code=0
    concrete_sail "$work/types" "$switch" sail --just-check --no-warn src/prelude.sail "$1" \
        >"$work/tmp/check" 2>&1 || code=$?
    escape=$(printf '\033')
    LC_ALL=C sed "s/$escape\\[[0-9;][0-9;]*m//g" "$work/tmp/check" >"$work/tmp/message"
    return "$code"
}

concrete_types() {
    mkdir "$work/types"
    concrete_stage "$1" "$2" "$3" "$work/types"
    root=$work/types/arm-v9.4-a
    cp "$4"/*.sail "$root/"
    concrete_check calls.sail || { echo 'positive trial' >&2; proof_die "$(tail -c 700 "$work/tmp/message")"; }
    : >"$work/tmp/refused"
    for variant in "$4"/*.sail; do
        name=${variant##*/}
        [ "$name" != calls.sail ] || continue
        ! concrete_check "$name" || proof_die "accepted $name"
        # A missing tool or a signal is no refusal of the declaration.
        [ "$code" -lt 126 ] || proof_die "Sail stopped with status $code on $name $(tail -c 700 "$work/tmp/message")"
        printf %s "$name" >"$work/tmp/name"
        proof_call "$work/tmp/line" typed_calls diagnostic "$work/tmp/name" "$4/calls.sail" "$variant" \
            "$work/tmp/message"
        printf '%s %s\n' "$name" "$(($(cat "$work/tmp/line")))" >>"$work/tmp/refused"
    done
    jq -nRacS '[inputs|split(" ")|{key:.[0],value:(.[1]|tonumber)}]|from_entries' <"$work/tmp/refused" >"$5"
    rm -rf "$work/types"
}

concrete_runner() {
    folder=$work/runner
    mkdir "$folder"
    cp "$1"/*.lean "$3" "$folder/"
    order=$2
    module=${3##*/}
    output=$4
    shift 4
    names=
    for input in "$@"; do
        cp "$input" "$folder/"
        names="$names ${input##*/}"
    done
    (
        cd "$folder" || exit 1
        export LEAN_PATH="$folder" LEAN_NUM_THREADS=1
        run() {
            code=0
            (ulimit -t 180 && exec "$lean/lean" -j1 -s131072 -DwarningAsError=true "$@") >stdout 2>stderr || code=$?
            if [ "$code" != 0 ] || [ -s stderr ]; then
                printf 'RAM interpreter ' >&2
                cat stdout stderr | tail -c 1500 >&2
                exit 1
            fi
        }
        for name in $order; do run -o "$name.olean" "$name.lean"; done
        # The names contain no spaces.
        # shellcheck disable=SC2086
        run --run "$module" $names
        mv stdout "$output"
    ) || exit 1
    rm -rf "$folder"
}

# The new archive is in $work/data. opt_out, opt_archive and opt_lean_bin
# are set. CLAIMS names the false claims in PLAN.
concrete_seal() {
    for module in "$5"/*.lean; do proof_place "$module" "${module##*/}"; done
    proof_json "$3" "/$4" >"$work/tmp/negative.json"
    if [ -n "$opt_out" ]; then
        proof_lean "$opt_lean_bin"
        proof_replay "$5" "$work/proof" 1
        imports=$(proof_value "$3" /imports)
        proof_reject "$work/proof" "$imports" "$work/tmp/negative.json"
        mv "$work/proof/logs" "$work/logs"
    else
        proof_recorded "$opt_archive" "$1"
        proof_logs "$work/tmp/recorded" "$5" "$work/logs"
    fi
    proof_archive modules "$work/logs" .log >"$work/logs.json"
    proof_validate "$5" "$work/logs"
    printf '%s' "$audited" >"$work/tmp/audited.json"
    identity=$(proof_archive seal compact "$work/data" "$2" logs "$work/logs.json" \
        audited "$work/tmp/audited.json" negative "$work/tmp/negative.json") || exit 1
    echo "Report $identity $audited declarations"
    deliver "$1"
}
