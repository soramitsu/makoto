#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/segment_frames
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# Independent zero-state projection. Exercise all 31 scalar and 32 SIMD
# registers and a complete 33-segment partition without archived recordings.
export LC_ALL=C
{
    printf '{"registers":{"pc":0,"sp":0,"nzcv":0'
    i=0
    while [ "$i" -lt 32 ]; do
        if [ "$i" -lt 31 ]; then printf ',"x%s":0' "$i"; fi
        printf ',"q%s":0' "$i"
        i=$((i+1))
    done
    printf '},"stack":"'
    printf '%08192d' 0
    printf '","result":"'
    printf '%0192d' 0
    printf '"}'
} > one
"$bin" snapshot one > actual
test "$(cat actual)" = '⟨0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0⟩'
printf '{"steps":20069979,"segments":[' >plan
printf '[' >states
cat one >>states
i=0
while [ "$i" -lt 33 ]; do
    name=caller
    count=600000
    if [ $((i%2)) -eq 1 ]; then name="batch"; fi
    if [ "$i" -eq 32 ]; then count=869979; fi
    if [ "$i" -ne 0 ]; then printf ',' >>plan; fi
    printf '{"name":"%s","steps":%s,"start":0,"stop":0}' "$name" "$count" >>plan
    printf ',' >>states
    cat one >>states
    i=$((i+1))
done
printf ']}' >>plan
printf ']' >>states
"$bin" render plan states > module
test "$(shasum -a 256 module | cut -d' ' -f1)" = 3360ba581dc50e3b55307b3825d93424ca1514e94c1f1b5f96bb8c1bb550dc7e

for change in 's/"x18":0/"x18":false/' 's/"sp":0/"sp":18446744073709551616/' \
              's/"q31":0/"q31":340282366920938463463374607431768211456/' \
              's/"x30"/"x31"/' 's/"nzcv":0/"nzcv":1/' 's/"stack":"0/"stack":"/'; do
    sed "$change" one >bad
    refuse snapshot bad
done
for change in 's/caller/batch/' 's/600000/false/' 's/600000/2000001/' \
              's/869979/869978/' 's/"stop":0/"stop":1/'; do
    sed "$change" plan >bad
    refuse render bad states
done
printf '[]' >bad
refuse render plan bad

# Seeded prefix sums include the initial zero row and the final partial batch.
src="$here/../RetailPrefixes.lean"
prefixes="$here/prefixes.json"
test "$("$bin" records "$src" "$prefixes")" = ok
cat "$src" "$src" >duplicate
refuse records duplicate "$prefixes"
refuse records "$src" bad
for change in 's/00000000000000000/00000000000000001/' 's/00/01/' 's/00/0 /' 's/00//'; do
    sed "$change" "$prefixes" >bad
    refuse records "$src" bad
done
echo 'Checked all retail frames, segment costs, ledger totals and malformed inputs'
