#!/bin/sh
# Select byte ranges in Makoto before asking the independent Core interpreter
# for its path terms. The transfer and fresh proof drivers use the same plan.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/../.." && pwd -P)
[ "$#" = 4 ] || exit 2
mode=$1
jobs=$2
catalog=$3
claims=$4
work=$jobs
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
selector=${MAKOTO_SLOT_STACK:-$(literal_build release/slot_stack)}
case $mode in
    progress) jq -ce '.leaves | sort' "$catalog" >"$jobs/names" ;;
    stores)
        # The Boolean mutation is mandatory even with a writer filter.
        jq -ce '.writers + ["payload::write_bool"] | unique' "$catalog" >"$jobs/names" ;;
    *) exit 2 ;;
esac
"$selector" scalar-entries "$jobs/core" "$jobs/ranges" "$jobs/names" "$jobs/image" >"$jobs/rows"
jq -er '.[] | @tsv' "$jobs/rows" >"$jobs/plan"
while read -r name id _ start stop; do
    dd if="$jobs/image" of="$jobs/$id.code" bs=4 skip=$((start/4)) count=$(((stop-start)/4)) 2>/dev/null
    [ "$(wc -c <"$jobs/$id.code")" -eq "$((stop-start))" ]
    if [ "$mode" = stores ] && [ "$name" = payload::write_bool ]; then
        "$claims" --change "$jobs/$id.code" >"$jobs/$id.changed"
    fi
done <"$jobs/plan"
"${PYTHON:-python3}" -IB "$native/core_verify.py" --observe-scalars "$mode" \
    "$jobs/image" "$jobs/core" "$jobs/rows" "$jobs"
