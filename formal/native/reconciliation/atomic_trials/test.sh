#!/bin/sh
# Compare independent corpus, driver, decoder and endpoint samples.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/atomic_trials"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cp "$here/fixtures/patterns.sail" source
cp "$here/fixtures/driver.c.in" driver
cp "$here/fixtures/seeds.txt" seeds
cp "$here/Invoke.c.in" invoke
digest() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
"$bin" corpus >cases
digest cases 985b2fb431a4084ef35fac4666e68bd4bb1d88b2ba72befb2a83839f32ccb60d
"$bin" driver driver invoke >program
digest program bed486557e26dcf646d6366c598e8d16d3f70f03ab17130f6a64743a26b92c9f
"$bin" predict source seeds >predictions
digest predictions 5c5fb8b994d136d09f1c12f0138bec14c2adb813108253ce2e72f8b1ea128ef8
awk 'BEGIN {for (i=0;i<528;i++) print i,i+1,3,4,5,"ok"}' >verdicts
"$bin" verdicts verdicts >summary
printf '%s\n' '{"steps":139656,"calls":1584,"reads":2112,"writes":2640}' | cmp - summary
reject() {
    if "$bin" "$@" >output 2>diagnostic || test -s output; then
        echo "accepted damaged input $*" >&2
        exit 1
    fi
    grep -qx 'invalid atomic trial' diagnostic
}
for token in 'static void invoke' 'sail_int number' 'if(!have_exception'; do
    grep -vF "$token" driver >changed
    reject driver changed invoke
done
for edit in '1,3d' '2s/525/526/' '1s/bitzero, //' '1s/bitone/bad/' '1s/bitzero/bitone/' 's/bitone/_/g;s/bitzero/_/g'; do
    sed "$edit" source >changed
    reject predict changed seeds
done
cat source source >changed
reject predict changed seeds
for edit in '1s/SEE i0/SEE i4/' '1s/R2 /R31 /' '1s/b64:1040/b64:1041/' '1s/R2 b64:/R2 b64:X/' '2d'; do
    sed "$edit" seeds >changed
    reject predict source changed
done
for edit in '1d' '$d' '1s/^0 /2 /' '2s/1 2/1 0/' '5s/ok/failed/' '1s/3 /x /' '1s/3 //' '1s/ok/ok x/' '1s/3 /18446744073709551615 /'; do
    sed "$edit" verdicts >changed
    reject verdicts changed
done
cat verdicts verdicts >changed
reject verdicts changed
echo 'Matched the 528 trials, 26 decoder slots, driver, register changes, RAM events and 25 refusals.'
