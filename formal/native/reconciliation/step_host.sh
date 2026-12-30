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

step_control() {
    proof_reader step_control
    "$reader" "$@"
}

# step_read OUTPUT PACKAGE ARGUMENT... keeps the reply of another reader.
step_read() {
    reply=$1
    proof_reader "$2"
    shift 2
    if ! "$reader" "$@" >"$reply" 2>"$work/reason"; then
        [ -s "$work/reason" ] || proof_die 'invalid Arm probe'
        cat "$work/reason" >&2
        exit 1
    fi
}

# step_emission MODEL PATCH DERIVED applies both wrapper edits to a copy.
step_emission() {
    entry=$(step_control entry "$1")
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

# step_match FILE SHA256 REASON. An empty digest comes from a failed reader
# and never matches.
step_match() { if [ -z "$2" ] || [ "$(step_digest "$1")" != "$2" ]; then proof_die "$3"; fi; }

# step_pin FILE SHA256 [DESTINATION] refuses other bytes and links.
step_pin() {
    if [ -L "$1" ] || [ ! -f "$1" ]; then proof_die "expected regular file $1"; fi
    step_match "$1" "$2" "wrong input ${1##*/}"
    [ "$#" = 2 ] || cp "$1" "$3"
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

step_quote_at() { printf '%s' "$2" >"$1.text"; proof_archive strings "$1.text" >"$1.json"; proof_json "$1.json" /0 >"$1"; }

# step_quote TEXT prints a JSON string.
step_quote() { printf '%s' "$1" >"$work/tmp/quoted"; proof_archive strings "$work/tmp/quoted" >"$work/tmp/quoted.json"; proof_json "$work/tmp/quoted.json" /0; }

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
    proof_json "$here/top_probes/abi.json" /runtime >"$work/runtime.json"
    for file in cJSON.c cJSON.h sail_config.c sail_config.h elf.c elf.h rts.c rts.h \
                sail.c sail.h sail_failure.c sail_failure.h; do
        step_pin "$1/$file" "$(proof_value "$work/runtime.json" "/$file")" "$2/$file"
    done
    [ "$(proof_archive count "$work/runtime.json")" = 12 ] || proof_die 'unexpected runtime files'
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
    step_control transcript "$work/trail" "$commands" "$transcript_key" >"$work/lean.json"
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

# Compile each module from text and pass it to the independent checker.
step_modules() {
    modules=$*
    for module in "$@"; do
        step_lean pass -o "$module.olean" "$module.lean"
        step_run pass leanchecker "$module"
    done
}

step_objects() { for module in $modules; do rm "$out/$module.olean"; done; }
