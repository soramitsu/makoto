#!/bin/sh
# Compare the selected functions against each released obligation list.
set -eu
cp "$native/s1_goals/subset.json" "$job/plan"
plan_names modules >"$job/pending"
plan_names roots >"$job/roots"
plan_names targets >"$job/targets"
calls theorems "$job/roots" "$job/pending" "$job/targets" >"$job/check.lean"
sh "$package/sources.sh" --roots DataSubsetCert >"$job/sources"
mkdir "$work"
tree=$(absolute "$work")
replay "$(absolute "$checked")"

"$S1_COMPARISON" packages windows-release >"$job/packages"
set --
for name in $(cat "$job/packages"); do
    inventory "$name" "$job/before-$name"
    cp "$job/before-$name/json" "$tree/$name.json"
    set -- "$@" "$tree/$name.json"
done
lean_run --run "$here/DataSubsetProbe.lean" "$@" >"$job/observed" || {
    tail -c 3500 "$job/observed" >&2
    exit 1
}
: >"$job/results"
{
    for name in $(cat "$job/packages"); do
        IFS= read -r observation || fail 'missing subset observation'
        printf '%s' "$observation" >"$job/row"
        before=$job/before-$name
        cmp "$before/json" "$tree/$name.json"
        unchanged "$name" </dev/null
        host value "$before/result" matched_ids >"$job/matched"
        "$S1_GOALS" --subset "$name" "$job/row" "$before/ukehi" "$job/matched" >"$job/result"
        printf '%s ' "$name" >>"$job/results"
        cat "$job/result" >>"$job/results"
        printf '\n' >>"$job/results"
    done
    if IFS= read -r extra || [ -n "$extra" ]; then fail 'extra subset observation'; fi
} <"$job/observed"
host subsets "$job/results" >"$job/ordered"
host summary "$job/ordered" >"$job/summary"
host canonical "$job/ordered" >"$job/report"
cp "$job/report" "$tree/subsets.json"
cat "$job/summary"
