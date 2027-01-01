# Shell operations shared by the proof archive drivers. Source this file
# with `here` set to the reconciliation directory. Makoto readers own every
# comparison and report byte. These functions start readers and Lean, keep
# temporary files and pass refusals on as exit status 1.
#
# PROOF_READERS may name a directory of executables built beforehand from
# this checkout. A missing reader is built once per run, with the
# self-hosted driver in MAKOTO_DRIVER or with KAMOTSU.

# A refusal ends a driver with status 1. Under proof_attempt it has the
# status 65, so that a failed copy, a missing tool or a killed reader is not
# taken for the refusal of a changed input.
refusing=

proof_die() {
    printf '%s\n' "$1" >&2
    exit "${refusing:-1}"
}

# proof_fail REASON ends a run that could not do its work. The mark reaches
# proof_attempt even where a test drops the status of its $( ).
proof_fail() {
    : >"$work/broken"
    printf '%s\n' "$1" >&2
    exit 1
}

# proof_attempt COMMAND... checks a changed input in a subshell. It sets
# `status` to 0, or to 65 for a refusal, whose reason is in
# $work/tmp/refusal. Any other end stops the driver. Call it as a plain
# statement, since a condition would disable set -e in the command.
proof_attempt() {
    set +e
    (
        set -e
        refusing=65
        "$@"
    ) >/dev/null 2>"$work/tmp/refusal"
    status=$?
    set -e
    if [ ! -e "$work/broken" ]; then
        [ "$status" != 0 ] || return 0
        # A full disk leaves no reason.
        [ "$status" != 65 ] || [ ! -s "$work/tmp/refusal" ] || return 0
    fi
    proof_told "$work/tmp/refusal"
    proof_die "a check of a changed input ended with status $status"
}

# Create the private directory. The caller installs no other EXIT trap.
#
# Bash 3.2 leaves the EXIT trap with status 0 after an unset variable or a
# syntax error. A driver therefore starts with `finished=` and sets
# finished=yes at the end of each successful route. Without the final mark
# the trap reports a failure. A driver that never sets `finished` keeps the
# status of the shell. The mark of proof_fail always ends with a failure.
#
# Bash also clears `set -e` inside $( ) unless it runs in POSIX mode. After
# `set -eu` a driver writes
#   [ -z "${BASH_VERSION:-}" ] || set -o posix
proof_start() {
    work=$(mktemp -d)
    work=$(CDPATH='' cd -- "$work" && pwd -P)
    trap 'status=$?; [ ! -e "$work/broken" ] || [ "$status" != 0 ] || status=1; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "${finished-yes}" = yes ] || exit 1' EXIT
    trap 'exit 1' HUP INT TERM
    mkdir "$work/readers" "$work/data" "$work/tmp"
}

# Set `reader` to the executable of one package.
proof_reader() {
    if [ -n "${PROOF_READERS:-}" ] && [ -x "$PROOF_READERS/$1" ]; then
        reader=$PROOF_READERS/$1
        return
    fi
    reader=$work/readers/$1
    [ ! -x "$reader" ] || return 0
    if [ -n "${MAKOTO_DRIVER:-}" ]; then
        sh "$here/../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$here/$1" "$reader" >&2 ||
            proof_fail "cannot build $1"
        return
    fi
    {
        mkdir -p "$work/packages/$1" &&
            cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/packages/$1/" &&
            "${KAMOTSU:-kamotsu}" --package "$work/packages/$1" build >&2 &&
            mv "$work/packages/$1/target/debug/$1" "$reader"
    } || proof_fail "cannot build $1"
    rm -rf "$work/packages/$1"
}

# proof_told FILE prints a kept refusal. It first reads the file to its end.
# A caller may have sent stderr to the same file, and cat would then append
# the file to itself until the disk is full.
proof_told() {
    proof_text=$(cat "$1") || exit 1
    printf '%s\n' "$proof_text" >&2
}

# proof_inputs NAME ARGUMENT... stops after the refusal of a changed input
# when a file given to the reader does not exist. Readers answer that with
# status 1 too, often with the text of a real refusal.
proof_inputs() {
    [ -n "$refusing" ] || return 0
    input_name=$1
    shift
    for input; do
        case $input in
            "$work"/* | "$here"/*) [ -e "$input" ] || proof_fail "$input_name has no input $input" ;;
        esac
    done
}

# proof_call OUTPUT PACKAGE ARGUMENT...
# An observation is never empty. Report the reason given by the reader. For
# a changed input only the status 1 of the reader is a refusal.
proof_call() {
    reply=$1
    call_name=$2
    proof_reader "$2"
    shift 2
    # A reply that cannot be written ends here, not as an answer.
    : >"$reply"
    : >"$work/reason"
    call_status=0
    "$reader" "$@" >"$reply" 2>"$work/reason" || call_status=$?
    [ "$call_status" != 0 ] || [ ! -s "$reply" ] || return 0
    if [ -s "$work/reason" ]; then proof_told "$work/reason"; else echo 'invalid Core inputs' >&2; fi
    [ -z "$refusing" ] || [ "$call_status" = 1 ] ||
        proof_fail "$call_name ended with status $call_status and no answer"
    proof_inputs "$call_name" "$@"
    exit "${refusing:-1}"
}

# The archive operations print their own refusals. The answer passes through
# $work/answer, so a pipe may have this function on its right side only after
# it has read all input.
proof_archive() {
    proof_reader proof_archive
    [ "$1" != publish ] || [ ! -e "$work/broken" ] || proof_fail 'an earlier step failed'
    : >"$work/answer"
    call_status=0
    "$reader" "$@" >"$work/answer" || call_status=$?
    [ "$call_status" -le 1 ] || proof_fail "proof_archive ended with status $call_status"
    if [ "$call_status" != 0 ]; then
        proof_inputs proof_archive "$@"
        return "${refusing:-1}"
    fi
    [ -s "$work/answer" ] || proof_empty "$@" || proof_fail "proof_archive $1 gave no answer"
    cat "$work/answer" || proof_fail "cannot store the answer of proof_archive $1"
}

# proof_empty OPERATION ARGUMENT... holds where an empty answer is right: an
# empty file or string, or a directory or table without entries.
proof_empty() {
    case $1 in
        read) [ -e "$2" ] && [ ! -s "$2" ] ;;
        text) [ "$("$reader" get "$2" "${3:-}")" = '""' ] ;;
        tables) [ "$("$reader" count "$2" "$3")" = 0 ] ;;
        manifest | logs)
            for empty_module in "$2"/*.lean; do
                [ ! -e "$empty_module" ] || return 1
            done
            [ -d "$2" ]
            ;;
        *) return 1 ;;
    esac
}

# proof_value FILE POINTER prints a decoded string, proof_json one value.
proof_value() { proof_archive text "$1" "$2"; }
proof_json() { proof_archive get "$1" "$2"; }

# proof_pinned KEY DIRECTORY DIGEST
# Authenticate an archive and copy it to $work/parent/KEY.
proof_pinned() {
    mkdir -p "$work/parent"
    proof_archive pinned "$2" "$3" "$work/parent/$1" >/dev/null || exit 1
}

# proof_split FILE HEAD TAIL separates the header line of an observation.
proof_split() {
    head -n 1 "$1" >"$2"
    tail -n +2 "$1" >"$3"
}

# proof_place SOURCE NAME adds one file to the new archive.
proof_place() {
    if [ -e "$work/data/$2" ]; then proof_die 'duplicate filename'; fi
    cp "$1" "$work/data/$2" || exit 1
}

# proof_shared DIRECTORY REASON
# Copy the Lean modules of a parent. A module that several parents hold
# must have the same bytes in each.
proof_shared() {
    for module in "$1"/*.lean; do
        [ -e "$module" ] || continue
        name=${module##*/}
        if [ -e "$work/data/$name" ]; then
            cmp -s "$module" "$work/data/$name" || proof_die "$2"
        else
            cp "$module" "$work/data/$name" || exit 1
        fi
    done
}

# proof_lean DIRECTORY checks the release and exports the environment that
# the Lean process and leanchecker use.
proof_lean() {
    lean=$(CDPATH='' cd -- "$1" && pwd -P) || exit 1
    version=$(LEAN_NUM_THREADS=1 "$lean/lean" --version) || exit 1
    case $version in
        'Lean (version 4.30.0,'*) ;;
        *) proof_die 'requires Lean 4.30.0' ;;
    esac
}

# proof_replay SOURCES ROOT JOBS
# Compile the modules in ROOT in dependency order and check each one with
# leanchecker. Keep the compiler output of module M in ROOT/logs/M.log.
proof_replay() {
    mkdir "$2" "$2/logs" || exit 1
    proof_archive modules "$1" >"$work/tmp/sources.json" || exit 1
    proof_call "$work/tmp/plan" kernel_bundle dispatch "$work/tmp/sources.json" "$2"
    total=$(wc -l <"$work/tmp/plan")
    total=$((total))
    count=0
    for level in $(cut -d' ' -f1 "$work/tmp/plan" | uniq); do
        sed -n "s/^$level //p" "$work/tmp/plan" >"$work/tmp/wave"
        (
            cd "$2" || exit 1
            export LEAN_PATH="$2" LEAN_NUM_THREADS=1 PATH="$lean:$PATH"
            xargs -n 1 -P "$3" sh -c '
                name=$2
                check() {
                    log=$1
                    shift
                    if ! "$@" >"$log" 2>&1 || grep -Eq "sorryAx|ofReduceBool" "$log"; then
                        echo "failed $name" >&2
                        tail -c 3000 "$log" >&2
                        exit 255
                    fi
                }
                check "logs/$name.log" "$1/lean" -j1 -s131072 -DwarningAsError=true \
                    -o "$name.olean" "$name.lean"
                check "$name.checked" "$1/leanchecker" "$name"
            ' sh "$lean" <"$work/tmp/wave" 2>"$work/tmp/failure"
        ) || { grep -v '^xargs: ' "$work/tmp/failure" >&2; exit 1; }
        while read -r name; do
            [ -e "$2/$name.checked" ] || proof_die 'missing kernel completion'
            count=$((count + 1))
            echo "$count/$total $name"
        done <"$work/tmp/wave"
    done
    [ "$count" -gt 0 ] || proof_die 'missing kernel completion'
}

# proof_reject ROOT IMPORTS CLAIMS
# Every false claim must fail on its own line. IMPORTS is text without a
# final newline and CLAIMS a JSON array of strings.
proof_reject() {
    proof_archive lines "$3" >"$work/tmp/claims" || exit 1
    printf '%s' "$2" >"$work/tmp/imports"
    proof_call "$work/tmp/examples" operand_audit examples "$work/tmp/imports" "$work/tmp/claims"
    proof_split "$work/tmp/examples" "$work/tmp/first" "$1/False.lean"
    status=0
    (
        cd "$1" || exit 2
        LEAN_PATH="$1" LEAN_NUM_THREADS=1 "$lean/lean" -j1 False.lean
    ) >"$work/tmp/false.log" 2>&1 || status=$?
    if [ "$status" != 1 ]; then
        echo 'unexpected Lean exit' >&2
        head -c 1500 "$work/tmp/false.log" >&2
        exit 1
    fi
    printf '%s %s' "$(cat "$work/tmp/first")" "$(proof_archive count "$3")" >"$work/tmp/lines"
    proof_reader operand_audit
    if ! "$reader" diagnostics "$work/tmp/lines" "$work/tmp/false.log" >"$work/tmp/located" 2>/dev/null ||
        [ ! -s "$work/tmp/located" ]; then
        echo 'unexpected negative replay' >&2
        head -c 1500 "$work/tmp/false.log" >&2
        exit 1
    fi
}

# proof_validate SOURCES LOGS sets `audited` to the number of declarations.
# LOGS holds the compiler output of each module in SOURCES as M.log.
proof_validate() {
    audited=0
    proof_reader operand_audit
    for module in "$1"/*.lean; do
        name=${module##*/}
        name=${name%.lean}
        number=$("$reader" audit "$module" "$2/$name.log" 2>/dev/null) || number=
        case $number in '' | *[!0-9]*) proof_die "invalid proof dependencies in $name" ;; esac
        audited=$((audited + number))
    done
}

# proof_logs REPORT SOURCES LOGS
# Take the recorded compiler output from an authenticated report. It must
# name exactly the modules in SOURCES.
proof_logs() {
    proof_json "$1" /logs >"$work/tmp/recorded.json" || exit 1
    proof_archive logs "$2" "$work/tmp/recorded.json" "$3" >/dev/null || exit 1
}

# proof_recorded ARCHIVE DIGEST reads the report that an earlier run sealed.
proof_recorded() {
    proof_archive read "$1/report.json" 1048576 "$2" >"$work/tmp/recorded" || exit 1
}
