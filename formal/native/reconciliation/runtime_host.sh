# shellcheck shell=sh
# Steps on the C runtime that runtime_repair.sh, runtime_replay.sh and
# runtime_replay_packet.sh share. Source this file with `here` set to the
# reconciliation directory. It loads integrated_host.sh and makes the
# private directory $work. Makoto readers own every edit and comparison.
#
#   runtime_model EVIDENCE              policy source in $stage and the
#                                       repaired runtime as $repaired
#   runtime_text OUT ARGUMENT...        one step of runtime_sources
#   runtime_harness OUT                 the driver with the reset choices
#   runtime_link FOLDER PROGRAM SAIL [FLAG...]
#                                       link the policy object, print the
#                                       path of the program
#   runtime_run OUT PROGRAM ARGUMENT... run it and refuse a diagnostic
#   runtime_repaired SOURCE OUT         the edit of the candidate
#   runtime_frame FILE                  one reply of a trial
#   runtime_unpack FILE LIMIT OUT       the one member of a gzip file
#   runtime_pack FILE OUT               a gzip file as in the reports
#   runtime_lean FOLDER PATH NAME       compile FOLDER/NAME.lean
#   runtime_rejected PLAN NUMBER FOLDER NAME
#                                       the edit has to fail in its theorem

# shellcheck source=integrated_host.sh
. "$here/integrated_host.sh"
# shellcheck source=answer_host.sh
. "$here/answer_host.sh"
stage=$work/stage
repaired=$work/repaired.c
runtime_plans=$here/runtime_sources

runtime_text() {
    runtime_output=$1
    shift
    proof_call "$runtime_output" runtime_sources "$@"
}

runtime_model() {
    mkdir "$stage"
    joint_stage policy "$1/qualification-sail-20261221" "$1/qualification-dispatch-20261221/arm64" "$stage"
    runtime_repaired "$stage/lib/sail.c" "$repaired"
}

# The one edit of the candidate. It applies only to the original function.
runtime_repaired() {
    proof_reader runtime_sources
    if "$reader" apply "$runtime_plans/repair.json" repair "$1" >"$2" 2>"$work/tmp/reason"; then
        [ -s "$2" ] || proof_die 'invalid Core inputs'
        return 0
    fi
    case $(cat "$work/tmp/reason") in
        'expected 1 of '*) proof_die 'single bit primitive changed' ;;
        *) proof_die "$(cat "$work/tmp/reason")" ;;
    esac
}

runtime_harness() {
    proof_call "$work/tmp/abi" step_control abi "$stage/armv9.c"
    proof_call "$1" mops_observer driver "$here/mops_observer/choices.c.in" "$work/tmp/abi" "$stage/armv9.c"
}

# opt_gmp is the GMP prefix. The object comes from joint_verify.
# It runs in a command substitution, so each step returns its failure.
runtime_link() {
    mkdir -p "$(dirname "$1")" && mkdir "$1" && cp "$stage"/lib/* "$1/" &&
        cp "${runtime_object:-$stage/armv9.o}" "$1/armv9.o" && cp "$3" "$1/sail.c" && cp "$2" "$1/trial.c" || return 1
    folder=$1
    shift 3
    joint_link_trial "$folder" "$opt_gmp" trial "$@"
}

# The program runs in its own folder and without input.
runtime_run() {
    runtime_output=$1
    program=$2
    shift 2
    (cd "$(dirname "$program")" && ulimit -t 900 && exec "$program" "$@") </dev/null >"$runtime_output" 2>"$work/tmp/diagnostic" ||
        proof_die "${program##*/} failed $(head -c 300 "$work/tmp/diagnostic")"
    [ ! -s "$work/tmp/diagnostic" ] ||
        proof_die "unexpected diagnostic $(head -c 300 "$work/tmp/diagnostic")"
}

# A reply as eight bytes of length and the text.
runtime_frame() {
    size=$(($(wc -c <"$1")))
    # The inner printf writes the octal escapes of the length.
    # shellcheck disable=SC2059
    printf "$(printf '\\%03o\\%03o\\%03o\\000\\000\\000\\000\\000' \
        "$((size&255))" "$((size>>8&255))" "$((size>>16&255))")"
    cat "$1"
}

# The reader uses a library. A private copy keeps the path to it.
runtime_unpack() {
    reader=$work/readers/gzip_member
    if [ -n "${PROOF_READERS:-}" ] && [ -x "$PROOF_READERS/gzip_member" ]; then
        reader=$PROOF_READERS/gzip_member
    elif [ ! -x "$reader" ]; then
        tree=$work/packages/tree/formal/native/reconciliation
        mkdir -p "$tree" "$work/packages/tree/libraries"
        cp -R "$here/gzip_member" "$tree/"
        cp -R "$here/../../../libraries/flate2" "$work/packages/tree/libraries/"
        "${KAMOTSU:-kamotsu}" --package "$tree/gzip_member" build >&2 || exit 1
        mv "$tree/gzip_member/target/debug/gzip_member" "$reader"
        rm -rf "$work/packages/tree"
    fi
    "$reader" "$1" "$2" "$3" || exit 1
    [ -f "$3" ] || proof_die "no member of ${1##*/}"
}

# The reports hold files that Python packed on macOS: level 9, no name, no
# time and system 19 in the header. gzip writes the same data after it.
runtime_pack() {
    printf '\037\213\010\000\000\000\000\000\002\023' >"$2"
    gzip -9 -n -c <"$1" | tail -c +11 >>"$2"
}

# The compiler output is in FOLDER/NAME.log and its status in `code`.
runtime_lean() {
    code=0
    (
        # With errexit, macOS sh gives a missing program status 1.
        set +e
        cd "$1" || exit 126
        LEAN_PATH="$1${2:+:$2}" LEAN_NUM_THREADS=1 "$lean/lean" -j1 -DwarningAsError=true \
            -o "$3.olean" "$3.lean"
    ) >"$1/$3.log" 2>&1 || code=$?
}

# After runtime_lean. Lean refuses a module with status 1. A signal or a
# missing compiler says nothing about the edited theorem.
runtime_rejected() {
    [ "$code" -le 1 ] || proof_die "Lean stopped with status $code on control $2 $(head -c 300 "$3/$4.log")"
    answer runtime_sources rejected "$1" "$2" "$3/$4.lean" "$4" "$3/$4.log" "$code" || exit 1
}
