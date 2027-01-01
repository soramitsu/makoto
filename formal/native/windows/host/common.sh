# Process host shared by the Windows audit commands. The Makoto checkers
# decide what a release or proof may contain. These functions pass them
# complete files and run the external tools. A command sets `win` to the
# directory above this one before loading the file.
# shellcheck shell=sh disable=SC2154

# Outside POSIX mode bash drops `set -e` inside a command substitution, so
# a check that failed there would go unnoticed.
# shellcheck disable=SC3040
[ -z "${BASH_VERSION:-}" ] || set -o posix
native=$(CDPATH='' cd -- "$win/.." && pwd -P)
root=$(CDPATH='' cd -- "$native/../.." && pwd -P)
start=$PWD
program=${0##*/}
usage="usage: $program [options]"

windows=false exe=''
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=true exe=.exe ;; esac

# A prefixed command names itself before the reason for its refusal.
prefix='' work=''
explain() {
    if [ -n "$prefix" ]; then
        printf '%s' "$prefix" >&2
        : >"$work/explained"
    fi
}
die() { explain; printf '%s\n' "$1" >&2; exit 1; }
refuse_usage() { printf '%s\n%s: error: %s\n' "$usage" "$program" "$1" >&2; exit 2; }

# A native jq would otherwise end each line with a carriage return.
if $windows; then jq() { command jq -b "$@"; }; fi
# JSON numbers must keep their spelling. Earlier jq releases would turn
# 1.0 into 1 or round a wide integer before a checker could refuse it.
# shellcheck disable=SC2016
if [ "$(jq -cn --argjson n '[1.0,9007199254740993]' '{n:$n}' 2>/dev/null || :)" != '{"n":[1.0,9007199254740993]}' ]; then
    die 'the Windows audits require jq 1.7 or later'
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/windows-audit.XXXXXXXX")
work=$(CDPATH='' cd -- "$work" && pwd -P)
workers='' child=''
# Bash 3.2 leaves with status 0 after an unset variable or a syntax error
# when an EXIT trap is set. Each command sets `finished` at the end of its
# successful route, so that an early end is a failure.
finished=''
release_work() {
    status=$?
    if [ "$status" = 0 ] && [ "$finished" != yes ]; then status=1; fi
    if [ "$status" != 0 ] && [ -n "$prefix" ] && [ ! -e "$work/explained" ]; then
        printf '%sa host command failed\n' "$prefix" >&2
    fi
    for worker in $workers $child; do kill "$worker" 2>/dev/null || :; done
    for worker in $workers; do wait "$worker" 2>/dev/null || :; done
    rm -rf "$work"
    [ "$status" = 0 ] || exit "$status"
}
trap release_work EXIT
trap 'exit 1' HUP INT TERM
# Several commands of one job can share the executables they build.
tools=${MAKOTO_WINDOWS_TOOLS:-$work/tools}
mkdir -p "$tools"
tools=$(CDPATH='' cd -- "$tools" && pwd -P)

absolute() {
    case $1 in /*|[A-Za-z]:*) printf '%s\n' "$1" ;; *) printf '%s/%s\n' "$start" "$1" ;; esac
}
# Paths inside JSON are not converted by the MSYS runtime.
host_path() { if $windows; then cygpath -m "$1"; else printf '%s\n' "$1"; fi; }
# Run a Windows program without rewriting arguments that look like paths.
native_tool() { MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*' "$@"; }
# bounded SECONDS PROGRAM ARGUMENT... stops the program after a time limit.
bounded() {
    seconds=$1 elapsed=0 bounded_status=0
    shift
    (
        MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*'
        export MSYS_NO_PATHCONV MSYS2_ARG_CONV_EXCL
        exec "$@"
    ) &
    child=$!
    while kill -0 "$child" 2>/dev/null; do
        if [ "$elapsed" -ge "$seconds" ]; then
            kill "$child" 2>/dev/null || :
            wait "$child" 2>/dev/null || :
            child=''
            die "${1##*/} did not finish within $seconds seconds"
        fi
        elapsed=$((elapsed+1))
        sleep 1
    done
    wait "$child" || bounded_status=$?
    child=''
    return "$bounded_status"
}

# produce PACKAGE OUTPUT builds a checker below $stage with KAMOTSU, which
# also proves its obligations. The private copy also holds the package that
# this one names.
produce() {
    case $1 in
        bundle_reader|bundle_zip) library=libraries/flate2 ;;
        review_policy) library=libraries/toml_v1 ;;
        core_sources) library=formal/native/core_tree ;;
        *) library='' ;;
    esac
    for part in "formal/native/windows/$1" $library; do
        mkdir -p "$stage/$part" || exit 1
        cp -R "$root/$part/src" "$root/$part/Kamotsu.toml" "$stage/$part/" || exit 1
    done
    producer=${KAMOTSU:-kamotsu}
    case $producer in */*|*\\*) producer=$(absolute "$producer") ;; esac
    "$producer" --package "$(host_path "$stage/formal/native/windows/$1")" build >&2 || exit 1
    mv -f "$stage/formal/native/windows/$1/target/debug/$1$exe" "$2" || exit 1
}
# Set checker to the executable of one package below formal/native/windows.
# MAKOTO_<PACKAGE> selects a prebuilt one, as in the package tests. KAMOTSU
# builds the others. On a POSIX system without it the self-hosted driver
# does, and its obligations stay unchecked. That driver does not run on Windows.
locate() {
    eval "checker=\${bin_$1:-}"
    if [ -n "$checker" ]; then return 0; fi
    chosen=MAKOTO_$(printf '%s' "$1" | tr '[:lower:]' '[:upper:]')
    eval "chosen=\${$chosen:-}"
    if [ -n "$chosen" ]; then
        checker=$(absolute "$chosen")
    else
        checker=$tools/$1$exe
        if [ ! -x "$checker" ]; then
            stage=$(mktemp -d "$tools/.build.XXXXXXXX") || exit 1
            if $windows || [ -n "${KAMOTSU:-}" ]; then
                produce "$1" "$checker"
                rm -rf "$stage"
            else
                seed=${MAKOTO_DRIVER:-}
                if [ -n "$seed" ]; then
                    seed=$(absolute "$seed")
                elif seed=$tools/driver && [ ! -x "$seed" ]; then
                    sh "$native/toolchain.sh" --prepare snapshot "$stage/driver" >&2 || exit 1
                    mv -f "$stage/driver" "$seed" || exit 1
                fi
                sh "$native/toolchain.sh" --ordinary "$seed" "$win/$1" "$stage/$1" >&2 || exit 1
                mv -f "$stage/$1" "$checker" && rmdir "$stage" || exit 1
            fi
        fi
    fi
    eval "bin_$1=\$checker"
}

# Build the checkers of a command once, before any concurrent task.
prepare_checkers() { for package do locate "$package"; done; }

# attempt OUTPUT PACKAGE ARGUMENT... publishes the output of a checker
# only after success. A silent success is a refusal. The reason stays in
# OUTPUT.log for a caller that has to name the failed step.
attempt() {
    sink=$1
    locate "$2"
    shift 2
    if "$checker" "$@" >"$sink.partial" 2>"$sink.log" && [ -s "$sink.partial" ] &&
            mv -f "$sink.partial" "$sink"; then return 0; fi
    rm -f "$sink" "$sink.partial"
    if [ ! -s "$sink.log" ]; then echo 'invalid Core inputs' >"$sink.log"; fi
    return 1
}
check() { attempt "$@" || { explain; cat "$1.log" >&2; exit 1; }; }
# Refuse with a last line that names the step.
brief=false
check_as() {
    label=$1
    shift
    attempt "$@" || {
        if ! $brief; then cat "$1.log" >&2; fi
        die "$label"
    }
}

# agree LABEL PACKAGE ARGUMENT... requires the checker's explicit consent.
agree() {
    label=$1
    shift
    verdict_file=$(mktemp "$work/verdict.XXXXXXXX")
    check "$verdict_file" "$@"
    [ "$(cat "$verdict_file")" = ok ] || die "$label"
    rm -f "$verdict_file" "$verdict_file.log"
}
# prefixed TEXT FUNCTION ARGUMENT... reports one cause after TEXT, below
# any output of an external tool that explains it.
prefixed() {
    prefix=$1 brief=true
    shift
    ( "$@" )
    prefix='' brief=false
}

# holds FILE FILTER answers a question about one JSON value. Only true and
# false are answers. Anything else, such as a file that jq cannot read, is
# a refusal, because a caller would otherwise skip a check.
holds() {
    answer=$(jq -c "$2" "$1") || die "invalid JSON in $1"
    case $answer in true) return 0 ;; false) return 1 ;; *) die "invalid JSON in $1" ;; esac
}
# Sorted compact ASCII JSON without a final newline.
encode() { jq -acjS "$@"; }
# Require a file with one JSON value. jq would ignore a NUL byte together
# with everything that follows it.
require_json() {
    { tr -d '\000' <"$1" | cmp -s - "$1" && jq -es 'length==1' <"$1" >/dev/null; } 2>/dev/null ||
        die "invalid JSON in $1"
}
# Print the original text of a file holding one JSON value. The checkers
# refuse repeated names, which a JSON parser would silently drop here.
embed() {
    require_json "$1"
    cat "$1"
}
# Compact one JSON document whose repeated names have no meaning here.
canonical() {
    require_json "$1"
    encode . "$1" || die "invalid JSON in $1"
}
# Add the original text of a JSON file to the nonempty object on stdin.
attach() {
    printf '{"%s":' "$1"
    embed "$2"
    printf ','
    tail -c +2
}
present() { [ -f "$1" ] || die "missing input $1"; }
# A file that od cannot read to its end leaves text that is not hexadecimal.
hex() { present "$1"; { od -An -v -tx1 "$1" || echo 'unreadable'; } | tr -d ' \n'; }
# unhex TEXT-FILE writes the bytes. xxd alone would skip or cut other text.
unhex() {
    present "$1"
    digits=$(($(wc -c <"$1")))
    [ $((digits%2)) = 0 ] && [ "$(($(tr -cd '0-9a-f' <"$1" | wc -c)))" = "$digits" ] || die 'invalid hexadecimal text'
    xxd -r -p <"$1"
}
lines() {
    # shellcheck disable=SC2016
    jq -acRs 'gsub("\r\n";"\n")|split("\n")|if .[-1]=="" then .[:-1] else . end' "$1"
}
if command -v sha256sum >/dev/null 2>&1; then
    sha256_stream() { sha256sum | cut -d ' ' -f1; }
else
    sha256_stream() { shasum -a 256 | cut -d ' ' -f1; }
fi
sha256() { present "$1"; sha256_stream <"$1"; }
# Independent framing of the identifiers in receipts and reviews.
digest() {
    present "$2"
    printf 'sha256:'
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | sha256_stream
}

# options "VALUE OPTIONS" "FLAGS" ARGUMENT... sets opt_NAME for each value,
# has_NAME for each option and argument_1, argument_2 and so on.
options() {
    accepted_values=" $1 " accepted_flags=" $2 "
    shift 2
    for name in $accepted_values $accepted_flags; do
        key=$(printf '%s' "${name#--}" | tr - _)
        eval "opt_$key='' has_$key=false"
    done
    arguments=0
    while [ "$#" -gt 0 ]; do
        name=$1 value='' inline=false
        shift
        case $name in
            --) while [ "$#" -gt 0 ]; do
                    arguments=$((arguments+1))
                    eval "argument_$arguments=\$1"
                    shift
                done
                break ;;
            --*=*) value=${name#*=} name=${name%%=*} inline=true ;;
            --*) ;;
            *)  arguments=$((arguments+1))
                eval "argument_$arguments=\$name"
                continue ;;
        esac
        case $name in *[!a-z-]*) refuse_usage "unrecognized arguments: $name" ;; esac
        key=$(printf '%s' "${name#--}" | tr - _)
        case $accepted_flags in *" $name "*)
            if $inline; then refuse_usage "argument $name: ignored explicit argument '$value'"; fi
            eval "has_$key=true"
            continue ;;
        esac
        case $accepted_values in *" $name "*) ;; *) refuse_usage "unrecognized arguments: $name" ;; esac
        if ! $inline; then
            case ${1-} in --*) set -- ;; esac
            if [ "$#" = 0 ]; then refuse_usage "argument $name: expected one argument"; fi
            value=$1
            shift
        fi
        eval "opt_$key=\$value has_$key=true"
    done
}
# expect "POSITIONAL NAMES" OPTION... refuses missing arguments and options
# together, then any argument that no name accounts for.
expect() {
    missing='' place=0
    for name in $1; do
        place=$((place+1))
        if [ "$place" -gt "$arguments" ]; then missing="$missing, $name"; fi
    done
    shift
    for name do
        key=$(printf '%s' "${name#--}" | tr - _)
        eval "present=\$has_$key"
        if ! $present; then missing="$missing, $name"; fi
    done
    if [ -n "$missing" ]; then refuse_usage "the following arguments are required: ${missing#, }"; fi
    if [ "$arguments" -gt "$place" ]; then
        eval "extra=\$argument_$((place+1))"
        refuse_usage "unrecognized arguments: $extra"
    fi
}
# Check the first positional argument before the options that follow it.
require_arch() {
    if [ "$arguments" = 0 ]; then return 0; fi
    case $argument_1 in x86_64|aarch64) ;;
        *) refuse_usage "argument arch: invalid choice: '$argument_1' (choose from x86_64, aarch64)" ;;
    esac
}
require_integer() {
    case $2 in ''|-|*[!0-9-]*|?*-*) refuse_usage "argument $1: invalid int value: '$2'" ;; esac
}
require_jobs() {
    if ! $has_jobs; then opt_jobs=2; fi
    require_integer --jobs "$opt_jobs"
    jobs=$opt_jobs
    [ "$jobs" -ge 1 ]
}

# pool COUNT COMMAND ARGUMENT... runs COMMAND ARGUMENT... INDEX for every
# index below COUNT, at most $jobs at a time. Tasks start in order and none
# starts after a failure. The first failure in that order is reported.
# A nonempty `progress` names a function to call as each prefix completes.
progress=''
pool() {
    pool_count=$1
    shift
    pool_state=$(mktemp -d "$work/pool.XXXXXXXX")
    pool_worker=0
    while [ "$pool_worker" -lt "$jobs" ] && [ "$pool_worker" -lt "$pool_count" ]; do
        pool_loop "$@" &
        workers="$workers $!"
        pool_worker=$((pool_worker+1))
    done
    pool_index=0
    while [ -n "$progress" ] && [ "$pool_index" -lt "$pool_count" ] && [ ! -e "$pool_state/stop" ]; do
        if [ -f "$pool_state/$pool_index/done" ]; then
            pool_index=$((pool_index+1))
            "$progress" "$pool_index" "$pool_count"
        elif pool_alive; then sleep 1; else break; fi
    done
    for worker in $workers; do wait "$worker" || :; done
    workers=''
    pool_index=0
    while [ "$pool_index" -lt "$pool_count" ]; do
        if [ -f "$pool_state/$pool_index/errors" ]; then cat "$pool_state/$pool_index/errors" >&2; fi
        if [ ! -f "$pool_state/$pool_index/done" ]; then exit 1; fi
        pool_index=$((pool_index+1))
    done
    rm -rf "$pool_state"
}
pool_alive() {
    for worker in $workers; do if kill -0 "$worker" 2>/dev/null; then return 0; fi; done
    return 1
}
pool_loop() {
    trap - EXIT
    trap 'if [ -n "$child" ]; then kill "$child" 2>/dev/null; fi; exit 1' HUP INT TERM
    workers='' child='' pool_index=0
    while [ "$pool_index" -lt "$pool_count" ] && [ ! -e "$pool_state/stop" ]; do
        if mkdir "$pool_state/$pool_index" 2>/dev/null; then
            pool_task "$@" "$pool_index" 2>"$pool_state/$pool_index/errors" &
            child=$!
            if wait "$child"; then : >"$pool_state/$pool_index/done"; else : >"$pool_state/stop"; fi
            child=''
        fi
        pool_index=$((pool_index+1))
    done
}
pool_task() {
    trap 'if [ -n "$child" ]; then kill "$child" 2>/dev/null; fi; exit 1' HUP INT TERM
    set -e
    child=''
    "$@"
}
