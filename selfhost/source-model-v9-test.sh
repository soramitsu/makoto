#!/bin/sh
# Check profile separation and the pinned 0.2 library kit with model v9.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-clause-kit.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

refuse() {
    expected=$1
    shift
    status=0
    "$d" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

for name in ipaddr module_lattice language_tags soranet_pq; do
    "$driver" lock "$kit/libraries/$name" > "$work/$name.lock"
    cmp "$kit/locks/$name" "$work/$name.lock"
done
for name in ipaddr module_lattice; do
    test "$(cut -d' ' -f2 "$work/$name.lock")" = "$(cut -d' ' -f3 "$pins/$name.pin")"
    refuse 1 source-model-candidate-v8 "$kit/libraries/$name" "$work/$name.lock"
done
# A constant loan requires the wide slice domain. Model 9 keeps the narrow one.
refuse 1 source-model-candidate-v9 "$kit/libraries/language_tags" "$work/language_tags.lock"

# A linked three-library graph from the narrow profile still has all 535 claims.
sed 's@model/8 archive-coverage-v176@model/9 archive-coverage-v178@' "$pins/soranet_pq.pin" > "$work/linked.pin"
"$d" source-model-candidate-v9 "$kit/libraries/soranet_pq" "$work/soranet_pq.lock" > "$work/linked"
cmp "$work/linked.pin" "$work/linked"
refuse 1 source-model-v8 "$kit/libraries/soranet_pq" "$work/linked.pin"

# Check the ordered open set on the intact 673-statement archive. No build
# can reach the output stream when a proof is missing.
refuse 3 source-model-v9 "$kit/libraries/ipaddr" "$pins/ipaddr.pin" --build
cmp "$pins/ipaddr.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 56

# The five closed observations need simultaneous Boolean and list values.
# This revision refuses their expansion before attempting any proof.
refuse 1 source-model-v9 "$kit/libraries/module_lattice" "$pins/module_lattice.pin" --build-checked
echo 'Verified the linked 535-claim candidate, the 56 open IP address claims and refusal of unsupported model observations.'
