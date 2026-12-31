#!/bin/sh
set -eu
cd "$1"
sys=$2
reject() {
    status=0
    ./closure "$1" "$2" > audit.out 2> audit.err || status=$?
    test "$status" = 1 && test ! -s audit.out && grep -q 'Invalid export' audit.err || exit 1
}
reject norm euler.ndjson
reject euler norm.ndjson
head -n 225 euler.ndjson > prefix
reject euler prefix
cp prefix unexpected
printf '%s\n' '{"axiom":{"name":42,"type":2}}' >> unexpected
reject euler unexpected
sed -n '1,225p;226q' euler.ndjson | sed '1s/lean4export/wrong/' > badbase
reject euler badbase
# Retain the name and axiom prefix but replace the whole type with Sort 0.
# This mutation must fail the independent type comparison.
sed '$s/"type":[0-9]*/"type":0/' euler.ndjson > changed.ndjson
./closure euler changed.ndjson > /dev/null
./statement changed.ndjson > changed.type
grep -Fxq 'Sort(0)' changed.type
if cmp -s euler.type changed.type; then exit 1; fi
# This is deliberately well framed, with an authentic axiom prefix and
# the correct root name. Its final proof is Sort 0. The kernel
# has to check the term even when the Makoto axiom gate succeeds.
sed '$s/"value":[0-9]*/"value":0/' euler.ndjson > invalid.ndjson
./closure euler invalid.ndjson > /dev/null
./statement invalid.ndjson > invalid.type
cmp euler.type invalid.type
status=0
env -i PATH="$sys/bin:/usr/bin:/bin" LEAN_SYSROOT="$sys" LEAN_PATH='' \
    leanchecker --from-export invalid.ndjson > control.log 2>&1 || status=$?
test "$status" = 1 && grep -q 'rejects the solution' control.log || { head -c 300 control.log >&2; exit 1; }
echo "Rejected proof with valid framing and an ill-typed final term"
