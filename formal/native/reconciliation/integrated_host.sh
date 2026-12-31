# Shared by the integrated_*.sh and effect_*.sh hosts. Source this file with
# `here` set to the reconciliation directory. It loads proof_host.sh and
# makes the private directory $work.
#
#   joint_stage combined|policy PACKET ARM DIR   derive a joint build source
#   joint_verify combined|policy BUILD DIR       authenticate a compiled one
#   joint_load combined|policy BUILD DIR REASON  only its source and object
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
# macOS /bin/sh ends with status 0 after an unset variable or a syntax
# error. Each host sets `finished` at the end of a complete run.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
parent=$work/parent

# A caller may run these functions after `if`, `!`, `&&` or `||` or inside
# $( ), where the shell ignores `set -e`. Each step therefore stops the
# (sub)shell itself. joint_library, absent and feed return their failure.

# archive_answer COMMAND ARGUMENT... is proof_archive for every command but `read`.
# These commands always print something. A reader that prints nothing has
# failed, whatever its status.
archive_answer() {
    proof_archive "$@" >"$work/tmp/archive_answer" || return $?
    if [ ! -s "$work/tmp/archive_answer" ]; then
        echo "no answer to $1" >&2
        return 1
    fi
    cat "$work/tmp/archive_answer"
}
proof_value() { archive_answer text "$1" "$2"; }
proof_json() { archive_answer get "$1" "$2"; }

# proof_pinned KEY DIRECTORY DIGEST and proof_reject as in proof_host.sh,
# with an answer of the reader that decides.
proof_pinned() {
    mkdir -p "$work/parent" || exit 1
    archive_answer pinned "$2" "$3" "$work/parent/$1" >/dev/null || exit 1
}
rejected() {
    proof_reject "$@"
    proof_call "$work/tmp/rejected" operand_audit diagnostics "$work/tmp/lines" "$work/tmp/false.log"
}

sha() { archive_answer digest "$1"; }

# same TEXT TEXT: equal, and not both lost by a failed lookup.
same() { [ -n "$1" ] && [ "$1" = "$2" ]; }

# json OUTPUT TEMPLATE FILE...
json() {
    packet_output=$1
    shift
    proof_call "$packet_output" json_packets build "$@"
}

# listed FILTER FILE prints the strings that a document lists. An empty list
# is a failure. `for` ignores a failed $( ), so assign the result first.
listed() {
    listed_rows=$(jq -r "$@") || exit 1
    [ -n "$listed_rows" ] || proof_die 'missing rows'
    printf '%s\n' "$listed_rows"
}

# parts FILE HEAD TAIL: proof_split, stopping also when the header is lost.
parts() {
    head -n 1 "$1" >"$2" || exit 1
    tail -n +2 "$1" >"$3" || exit 1
}

# source_file NAME [DIR] prints the path of a pinned Sail file that
# arm_sources copied to DIR, by default $stage.
source_file() {
    source_number=$(jq -e --arg name "$1" 'index($name)//empty|.+1' "${2:-$stage}/names.json") || exit 1
    printf '%s/arm/%03d' "${2:-$stage}" "$source_number"
}

# take SOURCE COPY LIMIT [SHA256]: read a regular file once and check it.
nothing=e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
take() {
    # An empty digest is a failed lookup, not a request to skip the check.
    if [ $# -gt 3 ]; then proof_archive read "$1" "$3" "$4" >"$2" || exit 1
    else proof_archive read "$1" "$3" >"$2" || exit 1
    fi
    # Only an empty file has an empty copy.
    [ -s "$2" ] || { [ ! -s "$1" ] && [ "${4:-$nothing}" = "$nothing" ]; } || proof_die 'invalid Core inputs'
}

# span FILE FROM TO prints a byte range. head -c refuses a zero count.
# tail may be interrupted when head has read enough. Another end is a failure.
span() {
    [ "$2" != "$3" ] || return 0
    rm -f "$work/tmp/cut" || return 1
    { tail -c "+$(($2+1))" "$1" || [ $? -gt 128 ] || : >"$work/tmp/cut"; } | head -c "$(($3-$2))" || return 1
    [ ! -e "$work/tmp/cut" ]
}

joint_profile() {
    if [ "$1" = policy ]; then echo "$here/constraint_guards/profile.json"
    else echo "$here/joint_build/profile.json"; fi
}
joint_pin() { proof_value "$(joint_profile "$1")" "/$2"; }

# The policy profile is pinned. It must name the joint build as its parent
# and the released runtime files next to the repaired sail.c.
joint_parent() {
    take "$(joint_profile policy)" "$work/policy.json" 16384 "$(joint_pin combined policy)"
    [ "$(jq -c --slurpfile joint "$(joint_profile combined)" --slurpfile released "$here/top_probes/abi.json" '
        $released[0].runtime as $files|.parent==$joint[0].report and
        $files["sail.c"]==$joint[0].originalRuntime and
        (.runtime|del(.["sail.c"]))==($files|del(.["sail.c"]))' "$work/policy.json")" = true ] ||
        proof_die 'different joint parent'
}

joint_runtime() {
    sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$2/release" >/dev/null ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    mkdir "$2/lib" || exit 1
    listed '.runtime|to_entries[]|"\(.value) \(.key)"' "$(joint_profile policy)" >"$2/runtime"
    while read -r expect part; do
        if [ "$part" = sail.c ]; then expect=$(joint_pin combined originalRuntime) || exit 1; fi
        take "$2/release/$part" "$2/lib/$part" 2097152 "$expect"
    done <"$2/runtime" || exit 1
    proof_call "$2/arith-shiftr.patch" a32_runtime patch "$2/release/sail.c"
    proof_call "$2/lib/sail.c" a32_runtime repair "$2/release/sail.c"
    rm -rf "$2/release" || exit 1
    joint_library "$2/lib" "$2" || proof_die 'wrong runtime'
}

# Compare every library file with the runtime table from joint_runtime.
joint_library() {
    while read -r expect part; do
        same "$(sha "$1/$part")" "$expect" || return 1
    done <"$2/runtime" || return 1
}

# arm_sources PACKET DIR: copy the pinned Sail files to DIR/arm in packet
# order. names.json has their names and source.sail the joined text.
arm_sources() {
    proof_call "$2/arm.json" arm_sources inspect new "$1/inputs/new/arm-v9.4-a"
    jq -c '[.inputs[][0]]' "$2/arm.json" >"$2/names.json" || exit 1
    listed '.inputs[]|"\(.[1]) \(.[0])"' "$2/arm.json" >"$2/pins"
    mkdir "$2/arm" || exit 1
    arm_count=0
    while read -r expect part; do
        arm_count=$((arm_count+1))
        arm_file=$(printf '%s/arm/%03d' "$2" "$arm_count")
        take "$1/inputs/new/arm-v9.4-a/$part" "$arm_file" 12582912 "$expect"
        # The joined text has a line feed between two files only.
        if [ "$arm_count" -gt 1 ]; then echo >>"$2/source.sail" || exit 1; fi
        cat "$arm_file" >>"$2/source.sail" || exit 1
    done <"$2/pins" || exit 1
}

# arm_model ARM DIR: the repaired translation and its definition index.
arm_model() {
    take "$1/compiler/fixed/arm-v9.4-a/c/armv9.c" "$2/original.c" 536870912 \
        "$(joint_pin combined original)"
    proof_call "$2/original.spans" compiler_views index "$2/original.c"
}

joint_stage() {
    joint_kind=$1
    joint_packet=$2
    joint_arm=$3
    joint_dir=$4
    if [ "$joint_kind" = policy ]; then
        arm_sources "$joint_packet" "$joint_dir"
        proof_call "$joint_dir/rows.json" constraint_guards source "$joint_dir/names.json" "$joint_dir"/arm/*
    fi
    arm_model "$joint_arm" "$joint_dir"
    joint_plan=$here/choice_trials/choices.json
    jq -c --slurpfile plan "$joint_plan" '. as $s|[$plan[0].choices[]|$s[.]]' "$joint_dir/original.spans" \
        >"$joint_dir/regions" || exit 1
    proof_call "$joint_dir/reply" choice_trials patch "$joint_plan" "$joint_dir/regions" "$joint_dir/original.c"
    parts "$joint_dir/reply" "$joint_dir/definitions" "$joint_dir/choices.patch"
    proof_call "$joint_dir/joint.c" joint_build model "$here/joint_build/profile.json" "$joint_plan" \
        "$joint_dir/reply" "$joint_dir/original.spans" "$joint_dir/original.c"
    joint_runtime "$joint_packet" "$joint_dir"
    proof_call "$joint_dir/joint.spans" compiler_views index "$joint_dir/joint.c"
    if [ "$joint_kind" = combined ]; then
        mv "$joint_dir/joint.c" "$joint_dir/armv9.c" || exit 1
        return
    fi
    proof_call "$joint_dir/rules.json" constraint_guards rules "$joint_dir/rows.json"
    jq -c --slurpfile p "$(joint_profile policy)" --slurpfile r "$joint_dir/rules.json" \
        '.[$p[0].call]+[$r[0]]' "$joint_dir/joint.spans" >"$joint_dir/edit" || exit 1
    proof_call "$joint_dir/edited" constraint_guards edit "$joint_dir/edit" "$joint_dir/joint.c"
    parts "$joint_dir/edited" "$joint_dir/patch.json" "$joint_dir/armv9.c"
    rm "$joint_dir/edited" || exit 1
    proof_call "$joint_dir/constraints.patch" json_packets text "$joint_dir/patch.json"
    same "$(sha "$joint_dir/armv9.c")" "$(joint_pin policy model)" ||
        proof_die "${joint_refusal:-changed policy source}"
}

# joint_load KIND BUILD DIR REASON: require the source and the library in
# DIR and the pinned object. Copy the checked object to DIR/armv9.o.
joint_load() {
    take "$2/armv9.c" "$3/built" 536870912 "$(joint_pin "$1" model)"
    joint_same=1
    cmp -s "$3/built" "$3/armv9.c" || joint_same=
    while read -r expect part; do
        take "$2/lib/$part" "$3/built" 1048576 "$expect"
        cmp -s "$3/built" "$3/lib/$part" || joint_same=
    done <"$3/runtime" || exit 1
    take "$2/armv9.o" "$3/armv9.o" 134217728 "$(joint_pin "$1" object)"
    rm "$3/built" || exit 1
    [ -n "$joint_same" ] || proof_die "$4"
}

# joint_verify KIND BUILD DIR: also require the build headers and the
# pinned executable.
joint_verify() {
    joint_load "$1" "$2" "$3" 'staged input drift'
    while read -r expect part; do
        case $part in *.h)
            take "$2/$part" "$3/built" 1048576
            cmp -s "$3/built" "$3/lib/$part" || proof_die 'changed build header' ;;
        esac
    done <"$3/runtime" || exit 1
    take "$2/armv9" "$3/built" 134217728 "$(joint_pin "$1" executable)"
    rm "$3/built" || exit 1
}

joint_compile() {
    same "$(sha "$2/armv9.c")" "$(joint_pin "$1" model)" || proof_die 'wrong build source'
    joint_include=$(CDPATH='' cd -- "$3" && pwd -P)/include || exit 1
    mkdir -- "$4" "$4/lib" || exit 1
    cp "$2/armv9.c" "$4/armv9.c" || exit 1
    while read -r expect part; do
        cp "$2/lib/$part" "$4/lib/$part" || exit 1
        case $part in *.h) cp "$2/lib/$part" "$4/$part" || exit 1 ;; esac
    done <"$2/runtime" || exit 1
    (cd "$4" && /usr/bin/clang -I "$joint_include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) ||
        proof_die 'model compilation failed'
    take "$4/armv9.o" "$2/armv9.o" 134217728 "$(joint_pin "$1" object)"
    mkdir "$work/link" || exit 1
    joint_program=$(joint_link "$1" "$3" "$here/joint_build/main.c" "$2" "$work/link") || exit 1
    cp "$joint_program" "$4/armv9" || exit 1
    chmod 755 "$4/armv9" || exit 1
    rm -rf "$work/link" || exit 1
}

# joint_link KIND GMP DRIVER DIR FOLDER [FLAG...]: DIR holds the checked
# lib/, runtime and armv9.o. FOLDER is a new directory for this link.
joint_link() {
    if ! same "$(sha "$4/armv9.o")" "$(joint_pin "$1" object)" || ! joint_library "$4/lib" "$4"; then
        proof_die 'mixed or stale joint link'
    fi
    cp "$4"/lib/* "$4/armv9.o" "$5/" || exit 1
    cp "$3" "$5/trial.c" || exit 1
    joint_gmp=$2
    joint_folder=$5
    shift 5
    joint_link_trial "$joint_folder" "$joint_gmp" trial "$@"
}

# Link staged sources after the caller has checked the complete input set.
joint_link_trial() {
    joint_folder=$(CDPATH='' cd -- "$1" && pwd -P) || exit 1
    joint_gmp=$(CDPATH='' cd -- "$2" && pwd -P) || exit 1
    joint_output=$3
    shift 3
    joint_sources=$(listed '.sources|join(" ")' "$here/joint_build/profile.json") || exit 1
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$joint_folder" && /usr/bin/clang -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$joint_gmp/include" "$@" \
        trial.c $joint_sources armv9.o -L "$joint_gmp/lib" -lgmp -lz -o "$joint_output") >&2 || proof_die 'trial link failed'
    echo "$joint_folder/$joint_output"
}

# host_options VALUES FLAGS REQUIRED "$@": set opt_NAME for each option and
# require one of --out and --archive. A dash in a name becomes a low line.
host_options() {
    host_values=" $1 "
    host_flags=" $2 "
    host_required=$3
    shift 3
    for host_name in $host_values $host_flags; do eval "opt_$(printf %s "$host_name" | tr - _)="; done
    while [ "$#" -gt 0 ]; do
        case $1 in --help|-h) usage; finished=yes; exit 0 ;; --*) ;; *) misuse "unrecognized arguments: $1" ;; esac
        host_name=${1#--}
        host_value=
        host_given=
        case $host_name in *=*) host_value=${host_name#*=}; host_name=${host_name%%=*}; host_given=1 ;; esac
        shift
        host_key=$(printf %s "$host_name" | tr - _) || exit 1
        case $host_flags in *" $host_name "*)
            [ -z "$host_given" ] || misuse "argument --$host_name: ignored explicit argument"
            eval "opt_$host_key=1"
            continue ;;
        esac
        case $host_values in *" $host_name "*) ;; *) misuse "unrecognized arguments: --$host_name" ;; esac
        if [ -z "$host_given" ]; then
            [ "$#" -gt 0 ] || misuse "argument --$host_name: expected one argument"
            host_value=$1
            shift
        fi
        [ -n "$host_value" ] || misuse "argument --$host_name: expected one argument"
        eval "opt_$host_key=\$host_value"
    done
    host_missing=
    for host_name in $host_required; do
        eval "host_value=\$opt_$(printf %s "$host_name" | tr - _)"
        [ -n "$host_value" ] || host_missing="$host_missing, --$host_name"
    done
    [ -z "$host_missing" ] || misuse "the following arguments are required: ${host_missing#, }"
    if [ -n "$opt_out" ] && [ -n "$opt_archive" ]; then
        misuse 'argument --archive: not allowed with argument --out'
    fi
    [ -n "$opt_out$opt_archive" ] || misuse 'one of the arguments --out --archive is required'
    # Some modes allow five Lean jobs.
    case ${opt_jobs:-1} in [1-4] | "${most_jobs:-4}") ;; *) misuse "argument --jobs: invalid choice: $opt_jobs" ;; esac
    joint_parent
    # A driver may name a function that checks more plans for every mode.
    ${host_plans:-:}
}
misuse() { usage >&2; echo "${0##*/}: error: $1" >&2; exit 2; }
absent() { [ ! -e "$1" ] && [ ! -L "$1" ]; }

# feed INPUT FOLDER SECONDS PROGRAM ARGUMENT...: run a trial program in its
# folder with the input on a pipe. A trial may fork. If its standard input
# were a file, a child that exits would move the read position of its parent.
feed() {
    [ -r "$1" ] || return 1
    rm -f "$work/tmp/cut" || return 1
    feed_status=0
    # A program may leave input unread. Every other end of cat is a failure.
    { cat "$1" || [ $? -gt 128 ] || : >"$work/tmp/cut"; } |
        (cd "$2" && ulimit -t "$3" && shift 3 && exec "$@") || feed_status=$?
    [ ! -e "$work/tmp/cut" ] || return 1
    return "$feed_status"
}

# seal_report PIN REPORT PLAN JOBS LABEL [DETAIL...]
# The new archive is in $work/data. Run Lean on its modules or take the
# recorded logs of --archive, then add the logs, the rejected claims and
# the file digests to REPORT and publish. PLAN has `imports` and `negative`.
# A Lean file that is not a module of the proof is in the directory $blobs.
seal_report() {
    seal_pin=$1
    seal_file=$2
    seal_plan=$3
    seal_jobs=$4
    seal_label=$5
    shift 5
    data=$work/data
    proof_json "$seal_plan" /negative >"$work/tmp/negative.json" || exit 1
    if [ -n "$opt_out" ]; then
        [ -n "$opt_lean_bin" ] || proof_die 'use --lean-bin with --out'
        proof_lean "$opt_lean_bin"
        proof_replay "$data" "$work/proof" "$seal_jobs"
        seal_imports=$(proof_value "$seal_plan" /imports) || exit 1
        rejected "$work/proof" "$seal_imports" "$work/tmp/negative.json"
        mv "$work/proof/logs" "$work/logs" || exit 1
    else
        [ -z "$opt_lean_bin" ] || proof_die 'use --lean-bin with --out'
        proof_recorded "$opt_archive" "$seal_pin"
        proof_logs "$work/tmp/recorded" "$data" "$work/logs"
    fi
    archive_answer modules "$work/logs" .log >"$work/logs.json" || exit 1
    proof_validate "$data" "$work/logs"
    if [ -n "${blobs:-}" ]; then
        for seal_blob in "$blobs"/*; do proof_place "$seal_blob" "${seal_blob##*/}"; done
    fi
    printf '%s' "$audited" >"$work/tmp/audited.json" || exit 1
    seal_identity=$(archive_answer seal compact "$data" "$seal_file" logs "$work/logs.json" \
        audited "$work/tmp/audited.json" negative "$work/tmp/negative.json") || exit 1
    if [ -n "$seal_label" ]; then
        seal_modules=$(find "$data" -name '*.lean' | wc -l) || exit 1
        set -- "$seal_label" "$seal_identity" "$((seal_modules))" modules "$audited" declarations "$@"
    else set -- Report "$seal_identity" "$audited" declarations
    fi
    echo "$*"
    deliver "$seal_pin"
}

# deliver PIN: compare $work/data with the archive or write the output.
deliver() {
    if [ -n "$opt_out" ]; then archive_answer publish out "$opt_out" "$work/data" "$1" >/dev/null || exit 1
    else archive_answer publish archive "$opt_archive" "$work/data" "$1" >/dev/null || exit 1
    fi
}
