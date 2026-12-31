#!/bin/sh
# Check the reached instruction bodies over the pinned retail trajectory.
# With --sail and --snapshot, regenerate the extension and compare the
# normal effect traces of the 35 reached execution routines as well. The
# symbolic audit is separate from the kernel replay.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: decode_bodies.sh --bundle FILE --bodies FILE --effects FILE'
    echo '                        [--lean-bin DIR --jobs 1..20 | --sources-only]'
    echo '                        [--sail FILE --snapshot FILE [--observations FILE] [--controls]]'
    echo '       decode_bodies.sh --reader-controls | --primitive-controls'
}
invalid() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
bundle='' bodies='' effects='' tools='' jobs=1 sail='' snapshot='' observations=''
controls=no replay=yes mode=audit
if test "$#" = 1; then
    case $1 in --reader-controls|--primitive-controls) mode=${1#--}; shift ;; esac
fi
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) controls=yes; shift; continue ;;
        --sources-only) replay=no; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    if test "$opt" = --jobs; then
        case $value in [1-9]|1[0-9]|20) jobs=$value; continue ;; *) invalid ;; esac
    fi
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $opt in
        --bundle) bundle=$value ;;
        --bodies) bodies=$value ;;
        --effects) effects=$value ;;
        --lean-bin) tools=$value ;;
        --sail) sail=$value ;;
        --snapshot) snapshot=$value ;;
        --observations) observations=$value ;;
        *) invalid ;;
    esac
done
if test "$mode" = audit; then
    test -n "$bundle" && test -n "$bodies" && test -n "$effects" || invalid
    if test -z "$sail$snapshot"; then
        test -z "$observations" && test "$controls" = no ||
            { echo 'supply --sail and --snapshot together for fresh observations or controls' >&2; exit 2; }
    else
        test -n "$sail" && test -n "$snapshot" ||
            { echo 'supply --sail and --snapshot together for fresh observations or controls' >&2; exit 2; }
    fi
    test "$replay" = no || test -n "$tools" ||
        { echo 'supply --lean-bin for replay' >&2; exit 2; }
fi

work=$(mktemp -d)
# sh can end with status 0 at an unset variable. Every complete route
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
join=${BODY_OBSERVATIONS:-$(tool body_observations)}
programs=${DECODE_PROGRAMS:-$(tool decode_programs)}
names=$here/decode_programs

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
# The tags are places in these two lists.
ask "$join" lists "$names/targets.json" "$names/enums.json" >/dev/null
# Does a check refuse its changed input? A reader refuses with status 1 and
# a reason. A missing reader, a signal, a file that cannot be written and a
# silent failure are errors of this run and stop the driver.
refuses() {
    for file in accepted refusal; do
        true >"$work/$file" || fail "cannot write $file"
    done
    status=0
    "$@" >"$work/accepted" 2>"$work/refusal" || status=$?
    if test "$status" = 0; then return 1; fi
    if test "$status" = 1 && test -s "$work/refusal"; then return 0; fi
    cat "$work/refusal" >&2
    fail "failed run of $(basename "$1") (status $status)"
}
# One step of such a check keeps its answer in a file, which cannot stay
# empty. The next reader would refuse a text that was cut short, so a step
# with a JSON answer has to leave complete values.
keep() {
    file=$work/$1
    shift
    true >"$file" || return 3
    "$@" >"$file" || return $?
    test -s "$file" || return 3
}
step() {
    keep "$@" || return $?
    jq -e true "$file" >/dev/null || return 3
}
# The refusal of a command as a JSON string, or an empty one.
reason() {
    if refuses "$@"; then ask "$join" explained "$work/refusal"
    else printf '""'
    fi
}
execution() {
    sh "$here/body_execution/run.sh" "$execute" "$1" "$2"
}
replay() {
    mkdir "$2"
    ask "$kernel" plan "$1" "$2" >"$2/plan"
    sh "$here/kernel_bundle/collect.sh" "$2" "$tools" "$3" "$4" "$5" || fail 'incomplete kernel replay'
    ask "$carry" reports "$2" "$1" "$2/complete" >"$work/reports"
}

# shellcheck source=body_observations/observe.sh
. "$here/body_observations/observe.sh"
# shellcheck source=body_observations/controls.sh
. "$here/body_observations/controls.sh"
case $mode in
    reader-controls) reader_controls; finished=yes; exit 0 ;;
    primitive-controls) primitive_controls; finished=yes; exit 0 ;;
esac

check=${TRAJECTORY_CHECKS:-$(tool trajectory_checks)}
carry=${CARRY_AUDIT:-$(tool carry_audit)}
dispatch=${DISPATCH_TABLES:-$(tool dispatch_tables)}
direct_sources "$bundle" "$work/base"
if test -n "$sail"; then
    observe
    reported 'changed symbolic execution observations'
    if test "$controls" = yes; then body_controls; fi
    raw=$work/bodies effect=$work/effect-files
else
    raw=$bodies effect=$effects
fi
assemble "$work/base" "$raw" "$effect" "$work/files"
if test -n "$sail"; then
    set -C
    cat "$raw" >"$bodies"
    cat "$effect" >"$effects"
    if test -n "$observations"; then cat "$work/evidence" >"$observations"; fi
    set +C
    echo 'Reproduced 62 pairs of decoders and compared normal helper traces in 35 pairs of routines.'
fi
count=$(ask "$carry" count "$work/files")
echo "Authenticated $count modules including extension 03a122631f4273a3f264a54cc119448675d3a88a915f05695dab22e4e3425be8"
if test "$replay" = no; then
    echo 'Skipped kernel replay (--sources-only).'
    finished=yes
    exit 0
fi
tools=$(CDPATH='' cd -- "$tools" && pwd -P)
"$tools/lean" --version >"$work/version"
"$carry" version "$work" >"$work/reply" && test -s "$work/reply" || fail 'requires Lean 4.30.0'
kernel=${KERNEL_BUNDLE:-$(tool kernel_bundle)}
replay "$work/files" "$work/proof" "$jobs" 262144 "$count"
ask "$join" base-reports "$work/reports" "$work/base" >"$work/direct"
ask "$check" verify direct "$work/direct" >/dev/null
ask "$join" conclusions "$work/reports" "$work/base" >/dev/null
echo 'Checked the two guarded projections at all 971 sites and all 20,069,979 steps.'
finished=yes
