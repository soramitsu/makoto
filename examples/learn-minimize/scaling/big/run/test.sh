#!/bin/sh
# Check the exact generated package, real threshold searches and the report
# parser in a disposable tree. Requires the same BSD time -l as big.sh.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/host.sh"
current=${1:-${KAMOTSU:-kamotsu}}
work=$(mktemp -d "${TMPDIR:-/tmp}/test-big-search.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
big_build
big_fixture
pinned() {
    actual=$(shasum -a 256 < "$fixture/$1")
    [ "${actual%% *}" = "$2" ] || { echo "unexpected $1 digest" >&2; exit 1; }
}
# Original fixture generated from seed 20261222.
pinned Kamotsu.toml 22e5000632baf8ad13980cdb3e90b14f8096b4c46460482fa1994b978d1df133
pinned src/cost.mkt d8ceb76c12cf8007b54151e4aea32e9487c224014678a44b7256f537e997e6a6
pinned src/cost.spec.mkt 98571828629c4c8a1e0df40e149e0f919dcd97e014c83fc0bfc44aa00c0c8968
[ "$(wc -l < "$work/plan")" -eq 15 ]
floor=-725107487987311593217535727581014995
[ "$(head -n 1 "$work/plan")" = 'needle 1 -' ]
[ "$(tail -n 1 "$work/plan")" = "needle 256 $floor" ]
big_measure "$current" 0 needle 1 - > "$work/row"
grep -Fq '| (checks only) | current | - | 1 | 0 |' "$work/row"
big_measure "$current" 0 bowl_16384 256 "$floor" > "$work/row"
grep -Fq '| `bowl_16384` | current | yes |' "$work/row"
grep -Fq ' | 16384 | ' "$work/row"

# An unsuccessful threshold still carries a report. Test a negative
# power of two outside the 128-bit domain and ties in all three units.
cat > "$work/record" <<'JSON'
{"kind":"status"}
{"kind":"learn","report":{"item":"cost::needle","evaluations":1,"best":{"value":"0"},"target_met":false,"model":{"observations":[{"input":["-340282366920938463463374607431768211456"]}]}}}
JSON
cat > "$work/clock" <<'TIME'
        0.125 real         1.25 user         0.125 sys
            2621440  maximum resident set size
TIME
row() {
    "$driver" 4 needle 1 256 "$1" "$2" 1
}
[ "$(row "$work/record" "$work/clock")" = '| `needle` | previous | no | 1 | 129 | 1.38 | 0.12 | 2 |' ]
for edit in 's/"0"/"-725107487987311593217535727581014996"/' \
            's/needle/endless/' 's/false/true/' 's/340282/3x0282/' \
            's/"evaluations":1/"evaluations":257/' '2d' '2p'; do
    sed "$edit" "$work/record" > "$work/bad"
    if row "$work/bad" "$work/clock" >/dev/null; then
        echo "accepted a changed report ($edit)" >&2
        exit 1
    fi
done
if row "$work/record" /dev/null >/dev/null; then exit 1; fi
echo 'BigInt search checks passed'
