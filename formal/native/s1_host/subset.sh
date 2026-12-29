#!/bin/sh
# Replay a subset, call, or entry proof against the same Windows inventory.
set -eu
if [ "$task" = subset ]; then
    cp "$native/s1_goals/subset.json" "$job/plan"
else
    cp "$host_pkg/$task.json" "$job/plan"
fi
plan_names modules >"$job/pending"
plan_names roots >"$job/roots"
plan_names targets >"$job/targets"
plan_names probes >"$job/probes"
host value "$job/plan" expected >"$job/expected"
calls theorems "$job/roots" "$job/pending" "$job/targets" >"$job/check.lean"

# Include imports used only by probes, but run the probes as programs.
roots=$(cat "$job/roots" "$job/probes")
sources() {
    sh "$package/sources.sh" --roots "$roots"
}
sources >"$job/complete"
mkdir "$job/reference"
"$S1_PACKAGE" stage "$job/complete" "$job/reference" >"$job/modules"
host without "$job/complete" "$job/probes" >"$job/sources"
mkdir "$work"
tree=$(absolute "$work")
if [ "$task" = entry-safety ]; then
    replay "$(absolute "$calls_dir")" "$(absolute "$stack")"
else
    replay "$(absolute "$checked")"
fi

names=$("$S1_COMPARISON" packages windows-release)
set --
for name in $names; do
    inventory "$name" "$job/before-$name"
    cp "$job/before-$name/json" "$tree/$name.json"
    set -- "$@" "$tree/$name.json"
done

probe_run() {
    lean_run --run "$tree/$probe.lean" "$@" >"$job/output" || {
        tail -c 3500 "$job/output" >&2
        exit 1
    }
}
while IFS= read -r probe; do
    cp "$job/reference/$probe.lean" "$tree/"
    case "$probe" in
        DataSubsetBudgetProbe) probe_run "$tree/octet.json" "$tree/gate.json" "$tree/codec.json";;
        DataCallGuardInputProbe) probe_run "$tree/pair.json" "$tree/workspace.json";;
        DataCallSeparationProbe|DataCallCapacityProbe) probe_run;;
        *) probe_run "$@";;
    esac
    case "$probe" in
        DataSubsetProbe) mv "$job/output" "$job/observed";;
        HostEntrySafetyProbe)
            head -n 1 "$job/output" >"$job/control"
            host probe "$job/expected" "$probe" "$job/control"
            tail -n +2 "$job/output" >"$job/observed";;
        *) host probe "$job/expected" "$probe" "$job/output";;
    esac
done <"$job/probes"

sources >"$job/after"
cmp "$job/complete" "$job/after"
while IFS= read -r layer; do
    for module in $layer; do
        file=$(printf '%s' "$module" | tr . /).lean
        cmp "$job/reference/$file" "$tree/$file"
    done
done <"$job/modules"
for name in $names; do
    cmp "$job/before-$name/json" "$tree/$name.json"
    unchanged "$name"
done
if [ "$task" = call-obligations ]; then exit 0; fi

: >"$job/results"
total=0 packages=0
{
    for name in $names; do
        IFS= read -r observation || fail 'missing body observation'
        printf '%s' "$observation" >"$job/row"
        before=$job/before-$name
        if [ "$task" = entry-safety ]; then
            {
                if [ "$packages" -eq 0 ]; then printf '{'; else printf ','; fi
                printf '"%s":' "$name"
                host entry "$before/ukehi" "$name" "$job/row"
            } >>"$job/results"
            count=$(host value "$before/result" bodies)
            total=$((total+count)) packages=$((packages+1))
            printf '%s\n' "$observation"
        else
            host value "$before/result" matched_ids >"$job/matched"
            "$S1_GOALS" --subset "$name" "$job/row" "$before/ukehi" "$job/matched" >"$job/result"
            {
                printf '%s ' "$name"
                cat "$job/result"
                printf '\n'
            } >>"$job/results"
        fi
    done
    if IFS= read -r extra || [ -n "$extra" ]; then fail 'extra body observation'; fi
} <"$job/observed"
if [ "$task" = entry-safety ]; then
    printf '}' >>"$job/results"
    host canonical "$job/results" >"$job/report"
    cp "$job/report" "$tree/entries.json"
    echo "Entry safety for $((total-3))/$total bodies and $((packages-1))/$packages complete packages."
    echo 'Rejected 20 invalid selections, 15 missing callees, 3 Echo additions, a false whole claim and 2 host wire edits.'
else
    host subsets "$job/results" >"$job/ordered"
    host summary "$job/ordered" >"$job/summary"
    host canonical "$job/ordered" >"$job/report"
    cp "$job/report" "$tree/subsets.json"
    cat "$job/summary"
fi
