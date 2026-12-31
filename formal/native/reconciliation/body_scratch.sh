#!/bin/sh
# Check the managed scratch cells in the 97 reached C bodies.
#
# The C model is read as data. The path readers select statements. A
# separate checker enforces the lifetime of each scratch cell, including
# the local tuple copies and managed arguments borrowed by execute calls.
# --inputs takes the files of an earlier observation instead of the sources.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: body_scratch.sh --bundle FILE --sail FILE --snapshot FILE --out FILE [--controls]'
    echo '       body_scratch.sh --inputs DIR --out FILE [--controls]'
}
invalid() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
bundle='' sail='' snapshot='' out='' inputs='' changes=no
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) changes=yes; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $opt in
        --bundle) bundle=$value ;;
        --sail) sail=$value ;;
        --snapshot) snapshot=$value ;;
        --inputs) inputs=$value ;;
        --out) out=$value ;;
        *) invalid ;;
    esac
done
test -n "$out" || invalid
if test -n "$inputs"; then test -z "$bundle$sail$snapshot" || invalid
else test -n "$bundle" && test -n "$sail" && test -n "$snapshot" || invalid
fi

work=$(mktemp -d)
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
# Run a reader. Its refusal can be silent, and an answer without a byte is a
# failure as well.
ask() {
    if ! "$@" >"$work/reply" 2>"$work/error" || ! test -s "$work/reply"; then
        if test -s "$work/error"; then cat "$work/error" >&2
        else echo "invalid input of $(basename "$1") $2" >&2
        fi
        exit 1
    fi
    cat "$work/reply"
}
execution() {
    sh "$here/body_execution/run.sh" "$execute" "$1" "$2"
}
programs=${DECODE_PROGRAMS:-$(tool decode_programs)}
execute=${BODY_EXECUTION:-$(tool body_execution)}
cells=${SCRATCH_AUDIT:-$(tool scratch_audit)}
layout=${SCRATCH_LAYOUT:-$(tool scratch_layout)}
typed=${SCRATCH_PROGRAMS:-$(tool scratch_programs)}
paths=${SCRATCH_PATHS:-$(tool scratch_paths)}
names=$here/decode_programs
# shellcheck source=body_observations/observe.sh
. "$here/body_observations/observe.sh"

reader=bodies fold='' ints=1194 bits=489 observed=unchecked
if test -n "$inputs"; then
    from=$inputs
    if test -e "$from/evidence"; then observed=checked; fi
    # The unfolded emulator has other cells and its own undefined_int.
    if test -e "$from/nofold"; then
        # Its counts belong to one model, which reader_checks recognizes.
        reader=nofold fold=-nofold
        scope=${READER_CHECKS:-$(tool reader_checks)}
        "$scope" nofold "$from/armv9.c" >"$work/scope" 2>"$work/error" || fail 'wrong scratch control'
        jq -e --slurpfile scope "$work/scope" '{I, B} == $scope[0].cells' "$from/nofold" >"$work/error" ||
            fail 'wrong scratch control'
        ints=$(jq .cells.I "$work/scope")
        bits=$(jq .cells.B "$work/scope")
    fi
else
    from=$work controls=no
    join=${BODY_OBSERVATIONS:-$(tool body_observations)}
    check=${TRAJECTORY_CHECKS:-$(tool trajectory_checks)}
    carry=${CARRY_AUDIT:-$(tool carry_audit)}
    dispatch=${DISPATCH_TABLES:-$(tool dispatch_tables)}
    direct_sources "$bundle" "$work/base"
    observe
    test "$(digest "$work/bodies")" = 03a122631f4273a3f264a54cc119448675d3a88a915f05695dab22e4e3425be8 ||
        fail 'changed body sources'
    reported 'changed execution observations'
    observed=$(digest "$work/evidence")
fi

# Every statement of the 97 functions with the cells that it touches.
programs_of() {
    ask "$cells" rows "$from/pairs" >"$work/rows"
    ask "$cells" functions "$work/rows" "$from/spans" >"$work/functions"
    ask "$layout" "$from/armv9.c" "$work/functions" >"$work/layout"
    ask "$cells" headers "$from/pairs" >"$work/headers"
    ask "$typed" "$reader" "$work/rows" "$work/layout" "$here/scratch_programs/signatures.json" \
        "$work/headers" >"$work/typed"
    ask "$cells" matched "$work/rows" "$work/typed" >"$work/programs"
}
# The statements that both path readers fetch, in order.
histories_of() {
    ask "$cells" "decodes$fold" "$names/enums.json" "$from/pairs" "$from/found" "$from/collected" >"$work/decodes"
    ask "$programs" paths "$work/decodes" >"$work/answers"
    ask "$cells" sites "$names/targets.json" "$from/pairs" "$work/rows" "$from/collected" "$work/answers" >"$work/reached"
    ask "$cells" requests "$from/pairs" "$from/collected" >"$work/jobs"
    execution "traces$fold" "$work/jobs" >"$work/traces"
    # An execution may stop at the first read of a retired cell. Check the
    # failing access before the refusal of the execution reader.
    ask "$cells" stopped "$names/targets.json" "$work/jobs" "$work/traces" >"$work/stopped"
    test "$(cat "$work/stopped")" = '[]' || ask "$paths" trace "$work/programs" "$work/stopped" >/dev/null
    ask "$cells" calls "$names/targets.json" "$work/jobs" "$work/traces" >"$work/calls"
    test "$observed" = unchecked ||
        ask "$cells" covered "$names/targets.json" "$work/jobs" "$work/traces" "$from/evidence" >/dev/null
    ask "$paths" coverage "$work/programs" "$work/reached" "$work/calls" >"$work/histories"
}
report_of() {
    ask "$cells" report "$(digest "$from/armv9.c")" "$work/layout" "$work/programs" "$work/jobs" \
        "$work/histories" "$ints" "$bits" "$1" "$observed"
}
# Run the checks for one changed text. The caller expects a refusal.
changed() {
    "$cells" edited "$work/plan" "$1" >"$work/row" || return 1
    "$typed" "$reader" "$work/row" "$work/layout" "$here/scratch_programs/signatures.json" \
        "$work/headers" >"$work/typed" || return 1
    "$cells" matched "$work/row" "$work/typed" >"$work/program" || return 1
    case $2 in
        decode)
            "$cells" "probe$fold" "$work/plan" "$1" "$names/enums.json" >"$work/request" || return 1
            "$programs" paths "$work/request" >"$work/answers" || return 1
            # A decoder can fail during an access. Replay the observed prefix
            # before checking completeness to preserve the specific refusal.
            "$cells" history "$work/plan" "$1" "$work/answers" >"$work/fetched" || return 1
            "$paths" trace "$work/program" "$work/fetched" >/dev/null || return 1
            "$cells" complete "$work/answers" >/dev/null || return 1 ;;
        execute)
            "$cells" job "$work/plan" "$1" >"$work/request" || return 1
            execution "traces$fold" "$work/request" >"$work/answers" || return 1
            "$cells" followed "$names/targets.json" "$work/request" "$work/answers" >"$work/fetched" || return 1
            "$paths" trace "$work/program" "$work/fetched" >/dev/null || return 1
            "$cells" calls "$names/targets.json" "$work/request" "$work/answers" >/dev/null || return 1 ;;
    esac
}
# Change actual statements, after checking the original pinned bytes.
controls_of() {
    ask "$cells" controls "$from/pairs" "$from/found" "$from/collected" "$work/jobs" >"$work/plan"
    n=$(jq length "$work/plan")
    i=0
    while test "$i" -lt "$n"; do
        label=$(jq -r ".[$i][0]" "$work/plan")
        kind=$(jq -r ".[$i][1]" "$work/plan")
        reason=$(jq -r ".[$i][5]" "$work/plan")
        if changed "$i" "$kind" 2>"$work/refusal"; then
            fail "accepted invalid scratch change $label"
        fi
        grep -Fq -- "$reason" "$work/refusal" ||
            fail "unexpected $label failure: $(head -n 1 "$work/refusal")"
        i=$((i+1))
    done
    jq -c 'map(.[0])' "$work/plan" >"$work/labels"
}
programs_of
histories_of
: >"$work/labels"
report_of "$work/labels" >"$work/report"
if test "$changes" = yes; then
    controls_of
    report_of "$work/labels" >"$work/report"
fi
set -C
cat "$work/report" >"$out"
set +C
count=$(jq .execute.counts.paths "$work/report")
echo "Checked 97 C functions and $count execution paths."
if test "$changes" = yes; then
    count=$(jq length "$work/labels")
    echo "Rejected $count altered cell histories."
fi
finished=yes
