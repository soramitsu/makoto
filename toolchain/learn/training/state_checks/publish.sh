#!/bin/sh
# Run the installed driver with its real compiler and clock. Reuse the
# independent reference packages, but never reuse their timing reports.
set -eu
[ "$#" = 3 ] || { echo 'usage: publish.sh KAMOTSU NEW_DIRECTORY CASE' >&2; exit 2; }
case "$1" in /*) driver=$1 ;; *) driver=$PWD/$1 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case "$3" in
    latency) group=replay_semantic_state_and_reject_changed_observations ;;
    synthesis) group=synthesis_replaces_a_wrong_mutable_body_and_publishes_a_replayable_proof ;;
    joint) group=synthesizes_joint_outputs_and_refuses_an_overfit_update ;;
    focused|selectors) group=focused_search_requires_each_family_and_replays_the_winner ;;
    *) echo "unknown case $3" >&2; exit 2 ;;
esac
name=$3
mkdir "$2"
cd "$2"
work=$(pwd -P)
mkdir home tmp source source/src
export LC_ALL=C HOME="$work/home" XDG_CACHE_HOME="$work/cache" TMPDIR="$work/tmp" ELAN_HOME="$work/no-elan"
export KAMOTSU_EVIDENCE_CACHE=off
archive=$here/../../refine_command/recorded/packages.txt
if [ "$name" = latency ]; then archive=$here/../../compare_command/recorded/state.txt; fi
awk -v title="$group" '
    /^; / { active=(substr($0,3)==title); next }
    active && /^run / {exit}
    active && /^put / {
        if (file!="") close(file)
        file=$2
        if (file !~ /^source\/(Kamotsu.toml|inputs.json|src\/step(\.spec)?\.mkt)$/) exit 1
        next
    }
    active && /^\|/ {print substr($0,2) >file}
    active && /^>/ {printf "%s",substr($0,2) >file}
' "$archive"
for f in Kamotsu.toml src/step.spec.mkt src/step.mkt; do [ -s "source/$f" ]; done
cp source/src/step.mkt original
learn() {
    (cd source && "$driver" --package "$PWD" --message-format json learn "$1" --semantic \
        --item step::exact --as step::preview --prove-equivalent all --out "$work/$2") >"$2.events" 2>"$2.log"
}
measured() {
    action=$1
    destination=$2
    shift 2
    (cd source && "$driver" --package "$PWD" --message-format json learn "$action" --semantic \
        --item step::exact --as step::preview --prove-equivalent all \
        --inputs inputs.json --optimize latency --selection native "$@" --out "$work/$destination") >"$destination.events" 2>"$destination.log"
}
reject() {
    code=0
    "$@" || code=$?
    [ "$code" = 1 ] && [ ! -e rejected ] && [ ! -L rejected ] || exit 1
}
replay() {
    "$driver" --package "$work/$1" --message-format json learn --check-equivalence >"$2.events" 2>"$2.log"
}
same() {
    cmp original source/src/step.mkt
    cmp source/Kamotsu.toml "$1/Kamotsu.toml"
    cmp source/src/step.spec.mkt "$1/src/step.spec.mkt"
}
if [ "$name" = latency ]; then
    printf '%s\n' '[[9,1],[0,0],[8,1]]' >source/inputs.json
    learn --compare plain
    [ ! -e plain/latency.json ]
    for destination in timed tied; do
        if [ "$destination" = tied ]; then
            printf '%s\n' '[[5,1]]' >source/tie.json
            measured --compare tied --tie-inputs tie.json
        else
            measured --compare timed
        fi
        same "$destination"
        for f in learn.json src/step.mkt src/step.spec.mkt; do cmp "plain/$f" "$destination/$f"; done
        replay "$destination" "$destination-with"
        mv "$destination/latency.json" "$destination.json"
        replay "$destination" "$destination-without"
        echo "$name $destination replayed with and without measurements"
    done
    exit 0
fi
case "$name" in
    synthesis)
        "$driver" --package "$work/source" test >test.log 2>&1
        reject learn --compare rejected
        printf '%s\n' '[[5,0]]' >source/tie.json
        measured --synthesize chosen --tie-inputs tie.json ;;
    joint)
        reject measured --synthesize rejected
        printf '%s\n' '[[0,0],[11,255],[8,3],[101,4]]' >source/inputs.json
        measured --synthesize chosen ;;
    focused)
        reject measured --synthesize rejected --schedule-families invert-exit,missing
        measured --synthesize chosen --schedule-families invert-exit ;;
    selectors)
        measured --synthesize chosen --schedule-families invert-exit@0,nested-continuation@0 ;;
esac
same chosen
mv chosen/synthesis.json chosen.json
replay chosen replay
if [ "$name" = synthesis ]; then
    "$driver" --package "$work/chosen" --message-format json learn --compare --semantic \
        --item step::exact --as step::preview --prove-equivalent all --out "$work/direct" >direct.events 2>direct.log
    cmp chosen/learn.json direct/learn.json
fi
echo "$name proof replayed without measurements"
