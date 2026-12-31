#!/bin/sh
# usage: ask_checker_test.sh [DRIVER ARGS...]
# Check ask_checker.sh. With a driver, also run it once as it is and then
# once for every command of every program that it calls, where that command
# ends with 0 and prints nothing. No such run may succeed or print a report.
# The programs are finished builds, each named by its variable. The word OUT
# in ARGS becomes the path of a new folder. TEST_SHELLS names the shells that
# run the driver, sh and bash by default.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "$1" >&2; exit 1; }

mkdir "$dir/private"
ask_dir=$dir/private
. "$here/ask_checker.sh"
program() { { echo '#!/bin/sh'; cat; } >"$dir/$1"; chmod +x "$dir/$1"; }
program answers <<'P'
printf 'a\0b\n\n'
echo note >&2
P
program silent </dev/null
program warns <<'P'
echo 'nothing to say' >&2
P
program refuses <<'P'
echo partial
echo 'changed input' >&2
exit 1
P
program mute <<'P'
exit 1
P
program aborts <<'P'
echo 'out of memory' >&2
exit 101
P
program killed <<'P'
kill -9 $$
P
# case PROGRAM STATUS VERDICT REASON ; an answer appears only with status 0.
while read -r name status verdict reason; do
    code=0
    ask_checker "$dir/$name" >"$dir/out" 2>"$dir/reason" || code=$?
    [ "$code" = "$status" ] && [ "$ask_verdict" = "$verdict" ] || fail "$name gave $code and $ask_verdict"
    if [ "$name" = killed ]; then cat "$dir/reason" >"$dir/ignored"
    else [ "$(cat "$dir/reason")" = "$reason" ] || fail "$name gave the reason $(cat "$dir/reason")"
    fi
    if [ "$name" = answers ]; then
        printf 'a\0b\n\n' | cmp -s - "$dir/out" || fail 'a changed answer'
    else [ ! -s "$dir/out" ] || fail "$name gave an answer"
    fi
done <<'CASES'
answers 0 answered
silent 1 failed invalid Core inputs
warns 1 failed nothing to say
refuses 1 refused changed input
mute 1 failed invalid Core inputs
aborts 101 refused out of memory
killed 137 failed
CASES
[ -z "$(ls -A "$ask_dir")" ] || fail 'a private file is left'
ask_dir=$dir/none
! ask_checker "$dir/answers" >"$dir/out" 2>"$dir/reason" || fail 'accepted a missing folder'
[ "$ask_verdict" = failed ] && [ ! -s "$dir/out" ] || fail 'answered without a folder'

if [ "$#" -gt 0 ]; then
    # Replace each program that a variable names by one that writes a log.
    mkdir "$dir/tools"
    for name in COLLECTED_CHAIN GROUPED_ISA GROUPED_REPORTS GROUPED_SOURCE GROUPED_STEPS HANDLER_CHECKS HIDDEN_GRAPH \
        HIDDEN_SOURCES IMAGE_FIELDS IMAGE_TOOL INSTRUCTION_TRIALS LINKED_CALLER MACHO_IMAGE MEMORY_FOOTPRINT PATH_CONTROLS \
        RELOCATION RETAIL_LINK RETAIL_SCHEDULE SAIL_HOST SAIL_MASKS SAIL_PACKETS SAIL_RESULTS SAIL_SNAPSHOT SAIL_TRIALS \
        SEGMENT_FILES SEGMENT_FRAMES SEGMENT_REPLAY SEGMENT_TRIAL STEP_CONTROLS STUDY_REPORTS SYMBOLIC_CIRCUIT \
        TIMED_CLOSURE VECTOR_CHECKS VECTOR_EVIDENCE VECTOR_PATHS VECTOR_PROOF VECTOR_TRIALS Z3
    do
        eval "real=\${$name:-}"
        [ -n "$real" ] || continue
        case $real in /*) ;; *) fail "$name needs an absolute path" ;; esac
        cat >"$dir/tools/$name" <<P
#!/bin/sh
echo "$name:\${1:-}" >>"$dir/log"
[ "\${SILENT_CHECKER:-}" != "$name:\${1:-}" ] || exit 0
exec "$real" "\$@"
P
        chmod +x "$dir/tools/$name"
        eval "export $name=\$dir/tools/$name"
    done
    # run SHELL COMMAND ; the status of the driver with this silent command.
    run() (
        SILENT_CHECKER=$2 shell=$1
        export SILENT_CHECKER
        rm -rf "$dir/new"
        : >"$dir/log"
        for word; do
            shift
            if [ "$word" = OUT ]; then word=$dir/new; fi
            set -- "$@" "$word"
        done
        shift 2
        "$shell" "$@" >"$dir/report" 2>"$dir/reason" </dev/null
    )
    run sh none "$@" || { cat "$dir/reason" >&2; fail 'the driver fails with all programs'; }
    LC_ALL=C sort -u "$dir/log" >"$dir/commands"
    [ -s "$dir/commands" ] || fail 'the driver calls no program of these variables'
    accepted=0
    while read -r command; do
        for shell in ${TEST_SHELLS:-sh bash}; do
            if run "$shell" "$command" "$@"; then echo "$shell accepted a silent $command" >&2; accepted=$((accepted+1))
            elif [ -s "$dir/report" ]; then echo "$shell printed a report with a silent $command" >&2; accepted=$((accepted+1))
            fi
        done
    done <"$dir/commands"
    [ "$accepted" = 0 ] || fail "$accepted runs with a silent program passed"
    echo "$(wc -l <"$dir/commands" | tr -d ' ') silent commands refused"
fi
echo passed
finished=yes
