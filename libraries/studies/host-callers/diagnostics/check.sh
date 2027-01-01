#!/bin/sh
# Regenerate the goals of trials, inspect their contracts and examples and
# compare them with the reviewed baselines. Run the tests of iroha_config
# and check the driver examples of iroha and iroha_p2p against actual results.
#   check.sh TRIALS TOOLS EXPORT... [--closed-tests] [--BASELINE] [--open-goals FILE] [--require-complete]
#   check.sh TRIALS TOOLS EXPORT... --check-paths
# TRIALS is the program of ../trials.sh and TOOLS a directory that ../../core.sh
# has filled. EXPORT holds the linked packages of a trial and their
# coverage.json, under makoto-linear/4 or, with --closed-tests, /5.
# One BASELINE can be compared:
#   modular-contracts      the strengthened sources and full coverage
#   all-regressions        every baseline that covers the export
#   config-regressions     iroha_config, with its tests and examples
#   record-regressions, consensus-regressions, shared-regressions,
#   stream-regressions, boundary-regressions, interface-regressions
#                          modules that iroha and iroha_p2p link
# A goal that is proved since then is accepted, a new gap is not. --open-goals
# writes all open goals with the kind and place of their items as TSV.
# --require-complete fails if any goal or specification rule is open.
# --check-paths only runs the two configuration readers without scratch space.
# BIN names the toolchain directory.
set -eu
usage() { sed -n '5,6s/^#   /usage: /p' "$0" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
folder=${here%/*}
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
trials=$(absolute "$1")
tools=$(CDPATH='' cd "$2" && pwd -P)
BIN=$(absolute "${BIN:-$here/../../../../target/toolchain}")
export BIN
shift 2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-host-study.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

closed='' baseline=none rows='' complete='' paths=''
: > "$work/exports"
while [ "$#" -gt 0 ]; do
    case $1 in
        --closed-tests) closed=$1 ;;
        --open-goals) [ "$#" -ge 2 ] && [ -n "$2" ] || usage; rows=$2; shift ;;
        --require-complete) complete=1 ;;
        --check-paths) paths=1 ;;
        --*)
            [ "$baseline" = none ] || usage
            case $1 in
                --modular-contracts) baseline=contracts ;;
                --all-regressions) baseline=all ;;
                --config-regressions) baseline=configuration ;;
                --record-regressions) baseline=records ;;
                --consensus-regressions) baseline=consensus ;;
                --shared-regressions) baseline=shared ;;
                --stream-regressions) baseline=streams ;;
                --boundary-regressions) baseline=boundaries ;;
                --interface-regressions) baseline=interfaces ;;
                *) usage ;;
            esac ;;
        *) (CDPATH='' cd "$1" && pwd -P) >> "$work/exports" ;;
    esac
    shift
done
[ -s "$work/exports" ] || usage

# Run without the user's settings, Lean or saved evidence.
mkdir "$work/home"
isolated() {
    env -u LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u ELAN_TOOLCHAIN HOME="$work/home" \
        ELAN_HOME="$work/absent-elan" PATH=/usr/bin:/bin:/usr/sbin:/sbin KAMOTSU_EVIDENCE_CACHE=off "$@"
}
check_paths() { isolated sh "$here/inspect.sh" "$tools" "$1" iroha_config --check-paths < /dev/null; }

if [ -n "$paths" ]; then
    if [ "$closed$rows$complete" ] || [ "$baseline" != none ]; then
        echo "check.sh: --check-paths does not measure proof coverage" >&2
        exit 2
    fi
    while IFS= read -r export; do check_paths "$export"; done < "$work/exports"
    exit
fi

incomplete=''
: > "$work/rows"
while IFS= read -r export; do
    rm -f "$work/goals" "$work/lines" "$work/gaps" "$work/open"
    "$trials" goals "$folder" "$export" ${closed:+"$closed"} > "$work/goals"
    IFS= read -r name < "$work/goals"
    case $name in
        iroha_config) run=--run ;;
        iroha|iroha_p2p) run=--outcomes ;;
        *) run='' ;;
    esac
    sed 1d "$work/goals" > "$work/inventory"
    isolated sh "$here/inspect.sh" "$tools" "$export" "$name" ${closed:+"$closed"} ${rows:+--open-goals} \
        ${run:+"$run"} < "$work/inventory" > "$work/lines"
    status=0
    open=-
    [ -z "$rows" ] || open=$work/open
    "$trials" check "$folder" "$export" "$baseline" "$work/lines" "$work/gaps" "$open" ${closed:+"$closed"} || status=$?
    case $status in 0) ;; 3) incomplete="${incomplete:+$incomplete, }${export##*/}" ;; *) exit "$status" ;; esac
    if [ "$name" = iroha_config ] && [ "$baseline" != none ]; then check_paths "$export"; fi
    cat "$work/gaps"
    [ -z "$rows" ] || cat "$work/open" >> "$work/rows"
done < "$work/exports"
if [ -n "$rows" ]; then
    { printf 'trial\tscope\tkind\tlocation\tclass\tid\tgoal_digest\topen_reason\n'; cat "$work/rows"; } > "$rows"
fi
if [ -n "$complete" ] && [ -n "$incomplete" ]; then
    echo "Open source goals or specification requirements in $incomplete" >&2
    exit 1
fi
