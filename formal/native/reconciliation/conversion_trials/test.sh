#!/bin/sh
# Expected file digests were frozen from the original interval reader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/conversion_trials
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
f=$here/fixtures
p=$f/patterns.json
check() {
    test "$(shasum -a 256 "$1" | cut -d ' ' -f1)" = "$2"
}
reject() {
    if "$bin" "$@" >bad 2>error || [ -s bad ]; then
        echo "accepted damaged input $*" >&2
        exit 1
    fi
    grep -q 'invalid conversion' error
}
{ printf '#include "sail.h"\n'; cat "$here/convert.c.in"; printf '\n'; } >sail.c
"$bin" check "$p" sail.c "$f/sail.h" "$here/convert.c.in" >cases
check cases fd58ed93925cce77bbaa70b63c28f0abcd48dc40fa275acde881bd4bf55eac17
"$bin" trials "$p" >other
cmp cases other
test "$(head -n 1 cases)" = '[6946,148,792,9]'
sed -n '2,802p' cases >inputs
sed -n '803,$p' cases >expected
"$bin" report "$p" "$f/ids.json" "$here/trial.c.in" >report
check report e6cd0061a541e40340d8ec9eea8d22ae3e1ed4e735a436e9fb0efbe0a5e618e1
"$bin" lean "$p" "$here/Prelude.lean.in" "$here/Converted.lean.in" >EffectRangeRows.lean
check EffectRangeRows.lean e5e8f99a4e94987d14b685f77fe111f371c69bd33d10733c8df983123d1a26e4
for row in '["leaf",2,1]' '["leaf",0,9223372036854775808]' '["leaf",-9223372036854775809,0]' \
           '["leaf",true,3]' '["quo",["leaf",-1,1],["leaf",1,2]]' \
           '["rem",["leaf",2,4],["leaf",0,3]]' '["below",["leaf",3,5],["leaf",0,3]]' \
           '["bad",["leaf",1,2],["leaf",2,3]]'; do
    printf '[%s]\n' "$row" >invalid
    reject trials invalid
done
cat sail.c sail.c >duplicate
reject check "$p" duplicate "$f/sail.h" "$here/convert.c.in"
sed 's/mpz_get_si/mpz_get_ui/' sail.c >changed
reject check "$p" changed "$f/sail.h" "$here/convert.c.in"
sed 's/int64_t/int32_t/' "$f/sail.h" >changed
reject check "$p" sail.c changed "$here/convert.c.in"
sed 's/cccc/CCCc/g' "$f/ids.json" >changed
reject report "$p" changed "$here/trial.c.in"
echo 'Matched all 148 endpoints, 801 cases, report and Lean source. Rejected twelve changes.'

if [ -n "${CONVERSION_GMP:-}" ]; then
    cp "$here/trial.c.in" trial.c
    "${CC:-cc}" -std=c11 -I"$f" -I"$CONVERSION_GMP/include" -L"$CONVERSION_GMP/lib" \
        trial.c sail.c -lgmp -o trial
    ./trial <inputs >answers
    cmp expected answers
    echo 'GMP matched every conversion'
fi

if [ "${CONVERSION_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH=$work
    for name in EffectProgram EffectRuntime EffectRanges EffectRangeRows; do
        if [ ! -f "$name.lean" ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean" >"$name.log" || {
            cat "$name.log" >&2
            exit 1
        }
        if grep -E 'sorryAx|ofReduceBool' "$name.log"; then exit 1; fi
        leanchecker "$name"
    done
    cat EffectRangeRows.log
fi
