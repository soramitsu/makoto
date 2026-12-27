#!/bin/sh
# Cross-archive regressions. The companion compare/check.sh verifies the
# full timing reports, including repeated-trial membership and counts.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
archives=$here
if [ -d "$here/archives" ]; then archives=$here/archives; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/optimizer-history.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
kamotsu=${KAMOTSU:-kamotsu}
cp -R "$here/coco/history/src" "$here/coco/history/Kamotsu.toml" "$tmp/"
cp "$here/summary/src/"number*.mkt "$here/summary/src/"trial*.mkt "$tmp/src/"
"$kamotsu" --package "$tmp" build >&2
driver=$tmp/target/debug/optimizer_history
mkdir "$tmp/summary"
cp -R "$here/summary/src" "$here/summary/Kamotsu.toml" "$tmp/summary/"
"$kamotsu" --package "$tmp/summary" build >&2
summary=$tmp/summary/target/debug/trial_summary
cd "$tmp"

check() {
    "$driver" "$@" || { echo "archive regression at $*" >&2; exit 1; }
}
reject() {
    if "$driver" "$@" >/dev/null 2>&1; then
        echo "accepted an altered archive at $*" >&2
        exit 1
    fi
}
unpack() {
    gzip -cd < "$archives/$1.csv.gz" > "$2"
}

# Both plans in revision order. Compare individual loss sets as well
# as their intersection and the focus groups at large dimensions.
set -- 1
for run in trials scaled; do
    for version in baseline blocks adaptive walsh ray projected recovery blended retraced; do
        unpack "$version/$run" "$version-$run"
        set -- "$@" "$version-$run"
    done
    unpack "$run" "$run"
    set -- "$@" "$run"
done
check "$@"

# The median remains blank when fewer than half reach the target.
"$summary" trials 0 1 33554430 > report
awk -F, '$1==640 && $2=="diag-CMA" && $3==50 {
    if ($4!=120 || $6!=49 || $16!="" || $17!="") exit 1
    found++
} END {if(found!=1)exit 1}' report
awk -F, -v OFS=, '!bad && $1==640 && $5=="diag-CMA" {$17=1; $18=1; bad=1} {print}' trials > early
if "$summary" early 0 1 33554430 >/dev/null 2>&1; then
    echo "accepted an impossible first-call hit" >&2
    exit 1
fi

# Cross-check command arguments are relation, left and right layout,
# expected key count, left and right file. Relations 0..3 check prefixes,
# preservation, unchanged reference solvers and exact previous replay.
check 0 0 0 1 4320 trials scaled
for run in trials scaled; do
    if [ "$run" = trials ]; then kind=0; else kind=1; fi
    previous=projected-$run
    for file in recovery-$run blended-$run retraced-$run "$run"; do
        check 0 1 "$kind" "$kind" 4320 "$previous" "$file"
        previous=$file
    done
    check 0 2 "$kind" "$kind" 4320 "retraced-$run" "$run"
done
unpack serial serial
unpack retraced/serial retraced-serial
check 0 1 2 2 864 retraced-serial serial
check 0 2 2 2 864 retraced-serial serial

# The earlier current-side observations become previous-side observations
# in five different files. Together they cover exactly 950 archived keys.
while read -r name first replay count; do
    unpack "$name" "$name"
    check 2 "$first" "$name"
    unpack "retraced/$name" "retraced-$name"
    check 0 3 4 3 "$count" "retraced-$name" "$replay"
done <<'CASES'
weierstrass 1 weierstrass 130
validation 2 validation 120
holdout 3 holdout 100
audit 4 audit 500
fresh 6 audit 100
CASES
unpack replay-times replay
check 0 0 5 5 4 replay audit
unpack fresh-fixed fixed
check 2 5 fixed
check 0 0 5 5 200 fixed fresh
for name in short short-repeat runtime-short runtime-short-repeat; do
    unpack "$name" early
    check 2 7 early
    check 0 0 5 5 200 early fixed
done
unpack sphere sphere
for name in sphere sphere-repeat runtime-sphere runtime-sphere-repeat; do
    unpack "$name" early
    check 2 8 early
    check 0 0 5 5 200 sphere early
done

unpack protected protected
check 2 9 protected
check 3 "$archives/screening-pilot.csv" "$archives/screening.csv"

# Mutation controls for prefix matching, paired membership and the
# early-screen transition. Keep all of the original archives untouched.
awk -F, -v OFS=, 'NR>1 {$4++} {print}' replay > wrong-seed
reject 0 0 5 5 4 wrong-seed audit
sed '$d' protected > missing
reject 2 9 missing
sed 's/^400,2048,269,/400,2048,268,/' "$archives/screening.csv" > changed
reject 3 "$archives/screening-pilot.csv" changed
echo "Optimizer history, 950 replays, paired prefixes and screening checks passed"
