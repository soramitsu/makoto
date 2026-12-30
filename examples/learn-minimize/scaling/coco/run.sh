#!/bin/sh
# A pool of persistent binding hosts consumes complete cases from coco_plan.
# Only publish a case once scale_results accepts the entire observation file.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/coco/build.sh"

mode=$1 work=$2 source=$3 runtime=$4 workers=$5 output=$6 kamotsu=$7
export MAKOTO_SCALE_RESULTS="$work/scale_results"
case $mode in
    --all) header=0; step=10; planning=0 ;;
    --observe) header=6; step=10; planning=1 ;;
    --studies) header=6; step=50; planning=2 ;;
    *) exit 2 ;;
esac

coco_plan "$here" "$work" coco
planner=$work/coco_plan
total=0
: > "$work/batches"
: > "$work/commands"
batch() {
    count=$(awk 'END {print NR}' "$1")
    if [ "$mode" = --all ]; then count=$((count-1)); fi
    [ "$count" -gt 0 ]
    "$planner" "$planning" "$1" "$workers" "$total" >> "$work/commands"
    printf '%s %s\n' "$count" "$2" >> "$work/batches"
    total=$((total+count))
}
if [ "$mode" = --studies ]; then
    while read -r name; do
        batch "$work/$name.plan" "$name"
    done < "$work/names"
else
    batch "$work/plan" ""
fi
[ "$total" -gt 0 ]
if [ "$workers" -gt "$total" ]; then workers=$total; fi
awk -v n="$workers" '
    { w=$1; sub(/^[0-9]+ /, "") }
    w==0 { for(i=1;i<=n;i++) print > (dir "/" i ".commands"); next }
    { print > (dir "/" w ".commands") }
' dir="$work" "$work/commands"

coco_compile "$here" "$work" "$kamotsu"
if [ "$mode" = --all ]; then
    left=$source right=-
elif [ "$source" -ef "$here/regions/previous.mkt" ]; then
    [ "$runtime" = normal ] || exit 2
    left=$work/previous.so right=$work/current.so
    seed=${MAKOTO_SEED:-$here/../../../target/selfhost/makoto-seed}
    sh "$here/coco/solver.sh" "$seed" "$left" previous
    sh "$here/coco/solver.sh" "$seed" "$right" current
else
    bridge=box
    if [ "$runtime" = --legacy-previous ]; then bridge=legacy; fi
    coco_solver "$here" "$work" previous "$source" "$bridge"
    coco_solver "$here" "$work" current "$here/../../../crates/makoto-learn/src"
    left=$work/previous/learn.so right=$work/current/learn.so
fi

worker() (
    set -efu
    dir=$work/worker.$1
    mkdir "$dir"
    (
        "$work/coco-record" jobs "$dir" "$left" "$right" "$runtime" < "$work/$1.commands" &&
            : > "$dir/success"
    ) | while read -r key args; do
        if [ "$key" = "done" ]; then break; fi
        # The host writes decimal arguments only, with globbing disabled.
        # shellcheck disable=SC2086
        "$MAKOTO_SCALE_RESULTS" $args < "$dir/$key.bin" > "$dir/$key.csv" || {
            echo "rejected COCO case $args" >&2
            exit 1
        }
        rm "$dir/$key.bin"
        # Warmup results are checked and discarded.
        if [ "$key" -ge 2 ]; then
            mv "$dir/$key.csv" "$work/$key.csv"
            printf '%s\n' "$key"
        fi
    done
    [ -f "$dir/success" ]
)

pool() (
    pids=
    i=1
    while [ "$i" -le "$workers" ]; do
        worker "$i" &
        pids="$pids $!"
        i=$((i+1))
    done
    status=0
    for pid in $pids; do
        wait "$pid" || status=1
    done
    if [ "$status" = 0 ]; then echo "done"; fi
)

publish() {
    if [ "$written" = "$limit" ]; then
        read -r limit name <&3
        path=$output
        if [ "$mode" = --studies ]; then path=$output/$name.csv; fi
        [ ! -L "$path" ]
        set -C
        exec 4> "$path"
        set +C
        "$MAKOTO_SCALE_RESULTS" "$header" >&4
        written=0
    fi
    cat "$work/$1.csv" >&4
    written=$((written+1))
    if [ "$written" = "$limit" ] || [ $((written % step)) = 0 ]; then
        printf '%s%s/%s cases\n' "${name:+$name }" "$written" "$limit"
    fi
}

join_cases() (
    exec 3< "$work/batches"
    limit=0 written=0 received=0 next=2
    while read -r key; do
        if [ "$key" = "done" ]; then
            [ "$received" = "$total" ] && [ "$written" = "$limit" ] || exit 1
            if [ "$mode" != --all ]; then [ "$next" = $((total+2)) ] || exit 1; fi
            exit 0
        fi
        received=$((received+1))
        if [ "$mode" = --all ]; then
            # Six-solver measurements historically stream in completion order.
            publish "$key"
        else
            # Version comparisons retain the original global plan order.
            while [ -f "$work/$next.csv" ]; do
                publish "$next"
                next=$((next+1))
            done
        fi
    done
    echo "COCO worker failure or incomplete case stream" >&2
    exit 1
)

pool | join_cases
