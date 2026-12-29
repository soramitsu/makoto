#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd "$here/../.." && pwd)
. "$root/tools/bench/run.sh"
bench_init 0 "$@"
set -- --architecture gnn --inputs "$here/graphs.json" --max-error 0 --selection native
status=0
"$kamotsu" --package "$here" learn --item relay::signal --as relay::preview "$@" \
    --hops 3 --out "$tmp/three" > "$tmp/control" 2>&1 || status=$?
if [ "$status" != 1 ] || [ -e "$tmp/three" ] || ! grep -q K0603 "$tmp/control"; then
    cat "$tmp/control" >&2
    exit 1
fi
bench_learn "$here" "$tmp/four" relay::signal relay::preview "$@" --hops 4
fit=$tmp/four/learn.json
jq -e '.model.hops == 4 and .validation.exact == 12' "$fit" >/dev/null
bench_selection "$fit" relay::signal gnn 0 >/dev/null
"$kamotsu" --message-format json --package "$tmp/four" test --native > "$tmp/results"
# Admitted examples must return the stated answer and agree on both backends.
jq -es '
    map(select(.kind == "example")) |
    (map(select(.stated_outcome_matches == true)|.name)|unique) as $actual |
    (map(select(.mode == "native" and .passed and (.skipped|not))|.name)|unique) as $native |
    ($native|length) == 7 and ([$native[] as $name | $actual[] | select(. == $name)] | length) == 5
' "$tmp/results" >/dev/null
echo "All seven native examples passed, including four unseen preview outputs."
if [ -n "$report" ]; then cp "$fit" "$report"; fi
