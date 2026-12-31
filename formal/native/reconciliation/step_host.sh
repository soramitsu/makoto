# Shell operations shared by the wrapper, live-width and Thumb drivers.
# Source proof_host.sh first. The native reader step_control owns every
# parsed tree, comparison and report byte. These functions start Lean,
# keep its transcript and place files in the new packet.

# step_start creates the private directory of proof_start. Some shells leave
# a script with status 0 after an unset variable or a syntax error when an
# EXIT trap is set. A driver sets `finished` at the end of each successful
# route, and any other end is an error.
step_start() {
    finished=
    proof_start
    trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
}

# A reader that ends with status 0 and without an answer has not done its
# work. proof_call and step_read keep an answer in a file and refuse an
# empty one. step_control does the same for its other callers and looks for
# the last file of a request that only writes files.
step_control() {
    proof_reader step_control
    case $1 in
        agreement|pinned)
            answer=$("$reader" "$@") || exit 1
            [ "$answer" = ok ] || proof_die "no answer to step_control $1"
            return ;;
        compare) written=$6/summary.json ;;
        extract) written=$7/summary.json ;;
        corrected) if [ "$#" -gt 5 ]; then written=$5/corrected.json; else written=$5/graph.json; fi ;;
        controls) written=$5/controls.json ;;
        gate) written=$5/thumb_abi.h ;;
        setup) written=$3/programs.json ;;
        split) written=$4 ;;
        report|collection) written=$2/$1.json ;;
        *)
            answer=$(mktemp "$work/tmp/answer.XXXXXX") || exit 1
            "$reader" "$@" >"$answer" || exit 1
            [ -s "$answer" ] || proof_die "no answer to step_control $1"
            cat "$answer" || exit 1
            rm "$answer"
            return ;;
    esac
    [ ! -e "$written" ] || proof_die "step_control $1 cannot replace ${written##*/}"
    "$reader" "$@" || exit 1
    [ -f "$written" ] || proof_die "step_control $1 did not write ${written##*/}"
}

# step_ask REQUEST FILE [POINTER] prints a short answer of proof_archive and
# step_count FILE the number of its entries. Assign them to a variable. The
# shell ignores the failure of a $( ) in most other places.
step_ask() {
    asked=$(proof_archive "$@") || exit 1
    [ -n "$asked" ] || proof_die "no answer to proof_archive $1"
    printf '%s' "$asked"
}
step_count() {
    number=$(step_ask count "$1") || exit 1
    case $number in *[!0-9]*) proof_die "no count of ${1##*/}" ;; esac
    printf '%s' "$number"
}

# step_read OUTPUT PACKAGE ARGUMENT... keeps the reply of another reader.
step_read() {
    reply=$1
    proof_reader "$2"
    shift 2
    if ! "$reader" "$@" >"$reply" 2>"$work/reason" || [ ! -s "$reply" ]; then
        [ -s "$work/reason" ] || proof_die 'invalid Arm probe'
        # Read the reason to its end first. The caller may have sent stderr
        # to the same file, and cat would then append the file to itself.
        told=$(cat "$work/reason") || exit 1
        printf '%s\n' "$told" >&2
        exit 1
    fi
}

# step_emission MODEL PATCH DERIVED applies both wrapper edits to a copy.
step_emission() {
    entry=$(step_control entry "$1") || exit 1
    # The two offsets are decimal numbers.
    # shellcheck disable=SC2086
    step_read "$work/tmp/packet" wrapper_repair emission "$here/wrapper_repair/plan.json" "$1" $entry
    step_control split "$work/tmp/packet" "$2" "$3"
    rm "$work/tmp/packet"
}

# step_new DIRECTORY creates the packet and sets `out` to its real path.
step_new() {
    mkdir -p -- "$(dirname -- "$1")"
    mkdir -- "$1" || exit 1
    out=$(CDPATH='' cd -- "$1" && pwd -P)
}

step_folder() { CDPATH='' cd -- "$1" && pwd -P; }

step_digest() { proof_archive digest "$1"; }

# step_sum OUTPUT FILE writes the digest of a file as a JSON string.
step_sum() {
    sum=$(step_digest "$2") || exit 1
    [ -n "$sum" ] || proof_die "unreadable file $2"
    step_quote "$1" "$sum"
}

# step_match FILE SHA256 REASON. An empty digest comes from a failed reader
# and never matches.
step_match() { if [ -z "$2" ] || [ "$(step_digest "$1")" != "$2" ]; then proof_die "$3"; fi; }

# step_pin FILE SHA256 [DESTINATION] refuses other bytes and links. The
# digest is taken from the private copy when there is a destination.
step_pin() {
    if [ -L "$1" ] || [ ! -f "$1" ]; then proof_die "expected regular file $1"; fi
    if [ "$#" = 2 ]; then
        step_match "$1" "$2" "wrong input ${1##*/}"
    else
        cp "$1" "$3.unread" || exit 1
        step_match "$3.unread" "$2" "wrong input ${1##*/}"
        mv "$3.unread" "$3" || exit 1
    fi
}

# step_inputs checks the plans that all four drivers read. A changed probe
# ABI could name another Sail runtime.
step_inputs() {
    repair=$here/wrapper_repair/plan.json
    probes=$here/top_probes/abi.json
    step_pin "$repair" 14e6b953c59fccb835bb9c4074e69bd496c217a88583c8a642857d08ca5b6c33
    step_pin "$probes" 094e9296af96fdfb11efa69fa45eb8a9d78c2abb57e45bcd9b5550736dbc6412
    step_control agreement "$probes" "$repair"
}

# step_trials checks the plan of the reset trials.
step_trials() {
    step_pin "$here/thumb_trials/plan.json" 6351a12087a3f337139a274ce4818c7c55c09fb9890934d1adc431f02a39830b
}

# step_differ A B succeeds for different files. A failed comparison is
# neither equal nor different.
step_differ() {
    compared=0
    cmp -s "$1" "$2" || compared=$?
    [ "$compared" -le 1 ] || proof_die "cannot compare $1"
    [ "$compared" = 1 ]
}

# step_judged FILE reads the refusals of edited bodies. A reader that ran
# out of room or lost a name, or a shell error, has not judged the edit.
step_judged() {
    [ -s "$1" ] || proof_die 'refusal without a reason'
    lost=0
    grep -Eq -e 'invalid (request or input|Core inputs)|(reader|helper) storage|(nested [a-z]+|wrapper step) limit' \
        -e 'missing (binding|definition) |step_control [a-z]+ did not write |[.]sh: (line )?[0-9]+: ' \
        -e 'no answer (to|from) |gave no answer' \
        "$1" || lost=$?
    [ "$lost" = 1 ] || proof_die "reader failure in ${1##*/}"
}

# Print names without quotes or backslashes as a JSON array.
step_list() {
    separator='['
    for word in "$@"; do
        printf '%s"%s"' "$separator" "$word"
        separator=','
    done
    [ "$separator" = ',' ] || printf '['
    printf ']'
}

# step_quote OUTPUT TEXT writes a JSON string.
step_quote() {
    printf '%s' "$2" >"$1.text" || exit 1
    proof_call "$1.json" proof_archive strings "$1.text"
    proof_call "$1" proof_archive get "$1.json" /0
}

# step_copy PACKAGE... places the source of each reader in the packet.
step_copy() {
    for package in "$@"; do
        [ ! -e "$out/$package" ] || continue
        mkdir -p "$out/$package"
        cp -R "$here/$package/src" "$here/$package/Kamotsu.toml" "$out/$package/"
        for file in "$here/$package"/*.json "$here/$package"/*.lean.in; do
            [ ! -f "$file" ] || cp "$file" "$out/$package/"
        done
    done
}

# step_runtime FOLDER checks and copies the Sail runtime of the probes.
step_runtime() {
    proof_call "$work/runtime.json" proof_archive get "$here/top_probes/abi.json" /runtime
    for file in cJSON.c cJSON.h sail_config.c sail_config.h elf.c elf.h rts.c rts.h \
                sail.c sail.h sail_failure.c sail_failure.h; do
        step_pin "$1/$file" "$(proof_value "$work/runtime.json" "/$file")" "$2/$file"
    done
    [ "$(proof_archive count "$work/runtime.json")" = 12 ] || proof_die 'unexpected runtime files'
}

# step_built FILE... names what Clang must have written.
step_built() { for file in "$@"; do [ -s "$file" ] || proof_die "Clang did not write ${file##*/}"; done; }

# step_timer builds the launcher that ends a program after 60 seconds.
step_timer() {
    "$clang" -std=c11 -O2 -Wall -Wextra -Werror "$here/path_controls/enter.c" -o "$work/enter" || exit 1
    step_built "$work/enter"
}
step_limited() { "$work/enter" --seconds 60 "$@"; }

# step_compiler OUTPUT writes the first line of the compiler version.
step_compiler() {
    if ! "$clang" --version >"$work/tmp/version" || [ ! -s "$work/tmp/version" ]; then
        proof_die 'no compiler version'
    fi
    step_quote "$1" "$(head -n 1 "$work/tmp/version")"
}

# step_flags ARGUMENT... runs Clang as the reset observations do.
step_flags() { set -- "$clang" -O0 -DHAVE_SETCONFIG -I "$gmp/include" "$@"; "$@"; }
step_support='elf.c rts.c sail.c sail_failure.c sail_config.c cJSON.c'

# step_transcript KEY starts lean.json. KEY names the output of a command.
step_transcript() {
    transcript_key=$1
    commands=0
    mkdir "$work/trail"
}

# step_run RESULT PROGRAM ARGUMENT... runs Lean in the packet. RESULT is
# pass, fail (any refusal) or false (a definitional equality refused).
step_run() {
    wanted=$1
    shift
    printf '%s' "$*" >"$work/trail/$commands.args"
    log=$work/trail/$commands.log
    status=0
    (
        program=$1
        shift
        CDPATH='' cd -- "$out" || exit 1
        LEAN_PATH=$out LEAN_NUM_THREADS=1 PATH=$lean:$PATH "$lean/$program" "$@"
    ) </dev/null >"$log" 2>&1 || status=$?
    printf '%s' "$status" >"$work/trail/$commands.status"
    commands=$((commands + 1))
    proof_call "$work/lean.json" step_control transcript "$work/trail" "$commands" "$transcript_key"
    cp "$work/lean.json" "$out/lean.json"
    case $wanted in
        pass) [ "$status" = 0 ] || step_failed 'proof failed' "$@" ;;
        *)
            if [ "$status" = 0 ] || [ "$status" -ge 128 ]; then step_failed 'false proof accepted' "$@"; fi
            # The backquotes are part of the Lean message.
            # shellcheck disable=SC2016
            [ "$wanted" = fail ] || grep -Fq 'Tactic `rfl` failed' "$log" ||
                step_failed 'negative proof did not fail by definitional equality' "$@"
            ;;
    esac
}

step_failed() {
    reason=$1
    shift
    printf '%s %s\n' "$reason" "$*" >&2
    head -c 1200 "$log" >&2
    exit 1
}

step_lean() { result=$1; shift; step_run "$result" lean -j1 -s262144 -M3000 -DwarningAsError=true "$@"; }

# step_version sets `version` to the answer of lean --version.
step_version() {
    step_run pass lean --version
    version=$(cat "$log")
    [ -n "$version" ] || proof_die 'no Lean version'
}

# leanchecker prints nothing about a module that it accepts. It must first
# refuse one that does not exist. The packet does not record this run.
step_checker() {
    refused=0
    (
        CDPATH='' cd -- "$out" || exit 0
        LEAN_PATH=$out LEAN_NUM_THREADS=1 PATH=$lean:$PATH "$lean/leanchecker" NoSuchModule
    ) </dev/null >"$work/tmp/checker" 2>&1 || refused=$?
    if [ "$refused" != 1 ] || ! grep -Fq NoSuchModule "$work/tmp/checker"; then
        proof_die 'leanchecker does not refuse a missing module'
    fi
}

# Compile each module from text and pass it to the independent checker.
step_modules() {
    modules=$*
    step_checker
    for module in "$@"; do
        step_lean pass -o "$module.olean" "$module.lean"
        [ -s "$out/$module.olean" ] || proof_die "Lean did not write $module.olean"
        step_run pass leanchecker "$module"
    done
}

step_objects() { for module in $modules; do rm "$out/$module.olean"; done; }
