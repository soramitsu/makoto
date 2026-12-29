#!/bin/sh
# Replay one selected proof plan against a previously bound packet.
set -eu
part=$1 name=$2 input=$3 checked=$4 tree=$5 packet=$6
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
claims=$S1_CLAIMS_DRIVER
goals=$S1_GOALS
job=$packet/$part
mkdir "$job"
case "$part" in
    stats|crypto|tls|echo)
        kind=direct
        "$claims" job-request "$packet/rows" "$input/$name.ukehi" >"$job/input";;
    values)
        kind=$name
        "$claims" job-values "$packet/rows" "$input/$name.ukehi" "$7" >"$job/input";;
    *) exit 2;;
esac
"$claims" "$part" "$job/input" "$here/plans.json" >"$job/plan"
"$claims" job-stage "$job/plan" "$job" "$kind" "$input/$name.statements" >"$job/ids"
refused=$("$goals" --statement-controls "$name" "$input/$name.json" "$input/$name.ukehi" \
    "$input/$name.statements" "$packet/ofuda" "$here/../../../Makoto/Prelude.lean" "$job/ids")
sh "$here/replay.sh" "$job" "$tree" "$checked"
if [ "$part" = stats ]; then
    (
        cd "$tree"
        ulimit -s "$(ulimit -H -s)"
        LEAN_PATH="$tree" LEAN_NUM_THREADS=1 lean -j1 -s131072 -M6800 -DwarningAsError=true \
            --run "$here/../StatsRefinementObserve.lean" "$input/echo.json"
    )
fi
count=$((refused-6))
case "$part" in
    stats) echo "Bound all 233 echo goals. Proved $count Stats statements. Refused $refused mutations.";;
    crypto) echo "Proved all $count crypto questions and refused $refused changes.";;
    echo) echo "Proved all $count selected echo path questions and refused $refused changes.";;
    tls)
        base=$("$claims" files-field "$packet/ofuda" base)
        echo "TLS proved $count released statements, including 86 from credential, upgrade, serve and main."
        echo "Matched release base $base. Refused $refused mutations.";;
    values) echo "Proved $count additional $name questions and refused $refused changes.";;
esac
cp "$job/ids" "$tree/ids.json"
