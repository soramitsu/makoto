#!/bin/sh
# The release catalogue is a trusted local input. There is no CLI flag
# for supplying new pins or weakening comparison of one family.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" test >&2
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    exe=$tmp/target/debug/goal_transitions
else
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
pins=$here/releases.json
reject() {
    reason=$1
    shift
    if "$exe" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected projection for $*" >&2
        exit 1
    fi
    if [ -n "$reason" ]; then grep -Fq "$reason" err; fi
}
printf '%s' '{"obligations":[{"id":"a#1","goal":1,"class":"assert","depends_on":[]}]}' >before
sed 's/"goal":1/"goal":2/' before >after
sed 's/"goal":1/"goal":2,"goal":1/' before >duplicate
reject 'a#1 changed' compare carry "$pins" before after
reject 'goal counts changed' compare payment "$pins" before after
reject 'payment receipt changed' compare room "$pins" before after
reject 'capacity receipt changed' compare grouped "$pins" before after
reject 'grouped receipt changed' compare count "$pins" before after
reject 'count-first receipt changed' compare delta "$pins" before after
reject '' compare carry "$pins" before duplicate
reject '' compare other "$pins" before after
reject '' compare carry "$pins" before after unexpected
sed 's/1796/1795/' "$pins" >edited
reject 'release catalogue changed' compare delta edited before after
mkdir -p pkg/src expected/src
for f in Kamotsu.toml src/reconciliation.mkt src/reconciliation.proof.mkt src/reconciliation.spec.mkt; do
    printf '%s\n' "$f" >"pkg/$f"
    cp "pkg/$f" "expected/$f"
done
reject 'source tree changed' project grouped "$pins" pkg expected pkg
printf 'edited\n' >pkg/src/reconciliation.spec.mkt
reject 'changed capacity source src/reconciliation.spec.mkt' project room "$pins" pkg expected pkg
echo 'Checked six release families, pins, malformed comparisons and regenerated source controls.'
