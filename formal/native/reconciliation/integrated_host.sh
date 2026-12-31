# Shared by the integrated_*.sh and effect_*.sh hosts. Source this file with
# `here` set to the reconciliation directory. It loads proof_host.sh and
# makes the private directory $work.
#
#   joint_stage combined|policy PACKET ARM DIR   derive a joint build source
#   joint_verify combined|policy BUILD DIR       authenticate a compiled one
#   joint_compile combined|policy DIR GMP BUILD  compile it with Clang
#   joint_link combined|policy GMP DRIVER DIR FOLDER [FLAG...]
#                                                link a trial, print its path
#
# joint_stage leaves armv9.c, lib/, choices.patch and arith-shiftr.patch in
# DIR. The policy build adds constraints.patch, rows.json, rules.json and
# source.sail. joint_build/profile.json and constraint_guards/profile.json
# contain all of the digests.

# shellcheck source=proof_host.sh
. "$here/proof_host.sh"
proof_start
parent=$work/parent

sha() { proof_archive digest "$1"; }

# json OUTPUT TEMPLATE FILE...
json() {
    packet_output=$1
    shift
    proof_call "$packet_output" json_packets build "$@"
}

# take SOURCE COPY LIMIT [SHA256]: read a regular file once and check it.
take() {
    if [ -n "${4:-}" ]; then proof_archive read "$1" "$3" "$4" >"$2" || exit 1
    else proof_archive read "$1" "$3" >"$2" || exit 1
    fi
}

joint_profile() {
    if [ "$1" = policy ]; then echo "$here/constraint_guards/profile.json"
    else echo "$here/joint_build/profile.json"; fi
}
joint_pin() { proof_value "$(joint_profile "$1")" "/$2"; }

joint_runtime() {
    sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$2/release" >/dev/null ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    mkdir "$2/lib"
    jq -r '.runtime|to_entries[]|"\(.value) \(.key)"' "$(joint_profile policy)" >"$2/runtime"
    while read -r pin name; do
        [ "$name" != sail.c ] || pin=$(joint_pin combined originalRuntime)
        take "$2/release/$name" "$2/lib/$name" 2097152 "$pin"
    done <"$2/runtime"
    proof_call "$2/arith-shiftr.patch" a32_runtime patch "$2/release/sail.c"
    proof_call "$2/lib/sail.c" a32_runtime repair "$2/release/sail.c"
    rm -rf "$2/release"
    joint_library "$2/lib" "$2" || proof_die 'wrong runtime'
}

# Compare every library file with the runtime table from joint_runtime.
joint_library() {
    while read -r pin name; do
        [ "$(sha "$1/$name")" = "$pin" ] || return 1
    done <"$2/runtime"
}

# arm_sources PACKET DIR: copy the pinned Sail files to DIR/arm in packet
# order. names.json has their names and source.sail the joined text.
arm_sources() {
    proof_call "$2/arm.json" arm_sources inspect new "$1/inputs/new/arm-v9.4-a"
    jq -c '[.inputs[][0]]' "$2/arm.json" >"$2/names.json"
    jq -r '.inputs[]|"\(.[1]) \(.[0])"' "$2/arm.json" >"$2/pins"
    mkdir "$2/arm"
    arm_count=0
    while read -r pin name; do
        arm_count=$((arm_count+1))
        arm_file=$(printf '%s/arm/%03d' "$2" "$arm_count")
        take "$1/inputs/new/arm-v9.4-a/$name" "$arm_file" 12582912 "$pin"
        # The joined text has a line feed between two files only.
        if [ "$arm_count" -gt 1 ]; then echo >>"$2/source.sail"; fi
        cat "$arm_file" >>"$2/source.sail"
    done <"$2/pins"
}

# arm_model ARM DIR: the repaired translation and its definition index.
arm_model() {
    take "$1/compiler/fixed/arm-v9.4-a/c/armv9.c" "$2/original.c" 536870912 \
        "$(joint_pin combined original)"
    proof_call "$2/original.spans" compiler_views index "$2/original.c"
}

joint_stage() {
    kind=$1
    packet=$2
    arm=$3
    stage=$4
    if [ "$kind" = policy ]; then
        arm_sources "$packet" "$stage"
        proof_call "$stage/rows.json" constraint_guards source "$stage/names.json" "$stage"/arm/*
    fi
    arm_model "$arm" "$stage"
    plan=$here/choice_trials/choices.json
    jq -c --slurpfile plan "$plan" '. as $s|[$plan[0].choices[]|$s[.]]' "$stage/original.spans" \
        >"$stage/regions"
    proof_call "$stage/reply" choice_trials patch "$plan" "$stage/regions" "$stage/original.c"
    proof_split "$stage/reply" "$stage/definitions" "$stage/choices.patch"
    proof_call "$stage/joint.c" joint_build model "$here/joint_build/profile.json" "$plan" "$stage/reply" \
        "$stage/original.spans" "$stage/original.c"
    joint_runtime "$packet" "$stage"
    proof_call "$stage/joint.spans" compiler_views index "$stage/joint.c"
    if [ "$kind" = combined ]; then
        mv "$stage/joint.c" "$stage/armv9.c"
        return
    fi
    proof_call "$stage/rules.json" constraint_guards rules "$stage/rows.json"
    jq -c --slurpfile p "$(joint_profile policy)" --slurpfile r "$stage/rules.json" \
        '.[$p[0].call]+[$r[0]]' "$stage/joint.spans" >"$stage/edit"
    proof_call "$stage/edited" constraint_guards edit "$stage/edit" "$stage/joint.c"
    proof_split "$stage/edited" "$stage/patch.json" "$stage/armv9.c"
    rm "$stage/edited"
    proof_call "$stage/constraints.patch" json_packets text "$stage/patch.json"
    [ "$(sha "$stage/armv9.c")" = "$(joint_pin policy model)" ] || proof_die 'changed policy source'
}

# joint_verify KIND BUILD DIR: require the source in DIR and the pinned
# object and executable. Copy the object that was checked to DIR/armv9.o.
joint_verify() {
    take "$2/armv9.c" "$3/built" 536870912 "$(joint_pin "$1" model)"
    same=1
    cmp -s "$3/built" "$3/armv9.c" || same=
    while read -r pin name; do
        take "$2/lib/$name" "$3/built" 1048576 "$pin"
        cmp -s "$3/built" "$3/lib/$name" || same=
    done <"$3/runtime"
    take "$2/armv9.o" "$3/armv9.o" 134217728 "$(joint_pin "$1" object)"
    [ -n "$same" ] || proof_die 'staged input drift'
    while read -r pin name; do
        case $name in *.h)
            take "$2/$name" "$3/built" 1048576
            cmp -s "$3/built" "$3/lib/$name" || proof_die 'changed build header' ;;
        esac
    done <"$3/runtime"
    take "$2/armv9" "$3/built" 134217728 "$(joint_pin "$1" executable)"
    rm "$3/built"
}

joint_compile() {
    [ "$(sha "$2/armv9.c")" = "$(joint_pin "$1" model)" ] || proof_die 'wrong build source'
    include=$(CDPATH='' cd -- "$3" && pwd -P)/include
    mkdir -- "$4" "$4/lib"
    cp "$2/armv9.c" "$4/armv9.c"
    while read -r pin name; do
        cp "$2/lib/$name" "$4/lib/$name"
        case $name in *.h) cp "$2/lib/$name" "$4/$name" ;; esac
    done <"$2/runtime"
    (cd "$4" && /usr/bin/clang -I "$include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) ||
        proof_die 'model compilation failed'
    take "$4/armv9.o" "$2/armv9.o" 134217728 "$(joint_pin "$1" object)"
    mkdir "$work/link"
    program=$(joint_link "$1" "$3" "$here/joint_build/main.c" "$2" "$work/link") || exit 1
    cp "$program" "$4/armv9"
    chmod 755 "$4/armv9"
    rm -rf "$work/link"
}

# joint_link KIND GMP DRIVER DIR FOLDER [FLAG...]: DIR holds the checked
# lib/, runtime and armv9.o. FOLDER is a new directory for this link.
joint_link() {
    if [ "$(sha "$4/armv9.o")" != "$(joint_pin "$1" object)" ] || ! joint_library "$4/lib" "$4"; then
        proof_die 'mixed or stale joint link'
    fi
    cp "$4"/lib/* "$4/armv9.o" "$5/"
    cp "$3" "$5/trial.c"
    gmp=$2
    folder=$5
    shift 5
    joint_link_trial "$folder" "$gmp" trial "$@"
}

# Link staged sources after the caller has checked the complete input set.
joint_link_trial() {
    folder=$(CDPATH='' cd -- "$1" && pwd -P)
    gmp=$(CDPATH='' cd -- "$2" && pwd -P)
    output=$3
    shift 3
    sources=$(jq -r '.sources|join(" ")' "$here/joint_build/profile.json")
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$folder" && /usr/bin/clang -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$gmp/include" "$@" \
        trial.c $sources armv9.o -L "$gmp/lib" -lgmp -lz -o "$output") >&2 || proof_die 'trial link failed'
    echo "$folder/$output"
}

# host_options VALUES FLAGS REQUIRED "$@": set opt_NAME for each option and
# require one of --out and --archive. A dash in a name becomes a low line.
host_options() {
    values=" $1 "
    flags=" $2 "
    required=$3
    shift 3
    for name in $values $flags; do eval "opt_$(printf %s "$name" | tr - _)="; done
    while [ "$#" -gt 0 ]; do
        case $1 in --help|-h) usage; exit 0 ;; --*) ;; *) misuse "unrecognized arguments: $1" ;; esac
        name=${1#--}
        value=
        given=
        case $name in *=*) value=${name#*=}; name=${name%%=*}; given=1 ;; esac
        shift
        key=$(printf %s "$name" | tr - _)
        case $flags in *" $name "*)
            [ -z "$given" ] || misuse "argument --$name: ignored explicit argument"
            eval "opt_$key=1"
            continue ;;
        esac
        case $values in *" $name "*) ;; *) misuse "unrecognized arguments: --$name" ;; esac
        if [ -z "$given" ]; then
            [ "$#" -gt 0 ] || misuse "argument --$name: expected one argument"
            value=$1
            shift
        fi
        [ -n "$value" ] || misuse "argument --$name: expected one argument"
        eval "opt_$key=\$value"
    done
    for name in $required; do
        eval "value=\$opt_$(printf %s "$name" | tr - _)"
        [ -n "$value" ] || misuse "the following arguments are required: --$name"
    done
    if [ -n "$opt_out" ] && [ -n "$opt_archive" ]; then
        misuse 'argument --archive: not allowed with argument --out'
    fi
    [ -n "$opt_out$opt_archive" ] || misuse 'one of the arguments --out --archive is required'
    case ${opt_jobs:-1} in [1-4]) ;; *) misuse "argument --jobs: invalid choice: $opt_jobs" ;; esac
}
misuse() { usage >&2; echo "${0##*/}: error: $1" >&2; exit 2; }
absent() { [ ! -e "$1" ] && [ ! -L "$1" ]; }

# seal_report PIN REPORT PLAN JOBS LABEL [DETAIL...]
# The new archive is in $work/data. Run Lean on its modules or take the
# recorded logs of --archive, then add the logs, the rejected claims and
# the file digests to REPORT and publish. PLAN has `imports` and `negative`.
seal_report() {
    report_pin=$1
    report=$2
    plan=$3
    jobs=$4
    label=$5
    shift 5
    data=$work/data
    proof_json "$plan" /negative >"$work/tmp/negative.json"
    if [ -n "$opt_out" ]; then
        [ -n "$opt_lean_bin" ] || proof_die 'use --lean-bin with --out'
        proof_lean "$opt_lean_bin"
        proof_replay "$data" "$work/proof" "$jobs"
        proof_reject "$work/proof" "$(proof_value "$plan" /imports)" "$work/tmp/negative.json"
        mv "$work/proof/logs" "$work/logs"
    else
        [ -z "$opt_lean_bin" ] || proof_die 'use --lean-bin with --out'
        proof_recorded "$opt_archive" "$report_pin"
        proof_logs "$work/tmp/recorded" "$data" "$work/logs"
    fi
    proof_archive modules "$work/logs" .log >"$work/logs.json"
    proof_validate "$data" "$work/logs"
    printf '%s' "$audited" >"$work/tmp/audited.json"
    identity=$(proof_archive seal compact "$data" "$report" logs "$work/logs.json" \
        audited "$work/tmp/audited.json" negative "$work/tmp/negative.json") || exit 1
    if [ -n "$label" ]; then
        modules=$(find "$data" -name '*.lean' | wc -l)
        set -- "$label" "$identity" "$((modules))" modules "$audited" declarations "$@"
    else set -- Report "$identity" "$audited" declarations
    fi
    echo "$*"
    deliver "$report_pin"
}

# deliver PIN: compare $work/data with the archive or write the output.
deliver() {
    if [ -n "$opt_out" ]; then proof_archive publish out "$opt_out" "$work/data" "$1" >/dev/null
    else proof_archive publish archive "$opt_archive" "$work/data" "$1" >/dev/null
    fi
}
