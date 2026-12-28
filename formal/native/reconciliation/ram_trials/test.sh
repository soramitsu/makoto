#!/bin/sh
# Four targets, two banks, two executions per request and address wraparound.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/ram_trials"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cp "$here/fixtures/"* "$work"
cd "$work"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "accepted changed input $*" >&2
        exit 1
    fi
    grep -q 'invalid memory' err
}
hash() {
    shasum -a 256 "$1" | cut -d' ' -f1
}
export LC_ALL=C
printf 4 >targets
# The only nonzero fields needed here are the low bytes of target and copy.
awk 'BEGIN {
    for (r=0; r<16; ++r) {
        for (b=0; b<280; ++b) printf "%c", (b==0 ? int(r/2)%4 : b==16 ? r%2 : 0)
    }
}' >requests
"$bin" gather requests endpoint.txt probes.txt targets >events
cmp events memory.txt
"$bin" serialize rows.json >events
cmp events memory.txt
test "$("$bin" validate events)" = '[8,{"accessed":6,"written":3,"R":9,"W":6}]'
"$bin" proof events "$here/Rows.lean.in" >proof
test "$(head -n1 proof | jq -cS .)" = '{"counts":{"R":9,"W":6,"accessed":6,"written":3},"longest":3,"nonzeroWrites":5,"patterns":{"R":3,"RW":1,"W":2,"empty":2},"rows":8,"spans":9,"unique":6}'
sed -n '2p' proof >table
tail -n+3 proof >rows
test "$(hash table)" = 0af72d7239c50f182be021e3bce441116d972ace1183488679a891974d518743
test "$(hash rows)" = 12097266db78949dcd3540a2d9c0d40a8fa63de731f3028ec4f766706f434beb
"$bin" instrument runtime.c.in "$here/Observer.c.in" >wrapped
test "$(hash wrapped)" = 445c97ae313691cf3fe86210657fd34a9f420b046cf24c3b7f31cb69b9a57545
set -- read-value write-value address wrong-op read-order write-order missing duplicate missing-row trailing
for mode do
    "$bin" "$mode" events >"$mode"
done
cat "$@" >changes
test "$(hash changes)" = b372a139462efec7a1573b7c70dab8c030ad38749e356c3ee150a322f74b00b1
# An initialized location is visible inside one child only. Nonzero loads
# are coherent but outside the scope of the current Lean corpus.
printf '0 2 W 1 9 R 1 9\n1 1 R 1 0\n' >good
"$bin" validate good >/dev/null
reject proof good "$here/Rows.lean.in"
sed '2s/1 0$/1 9/' good >bad
reject validate bad
for edit in '1s/0 0/00 0/' 's/W 1 132/W 1 256/' 's/R 0 0/R 0 1/' 's/18446744073709551615/18446744073709551616/' 's/W/Q/' 's/ 0 /  0 /'; do
    sed "$edit" events >bad
    reject validate bad
done
printf '[[["R",18446744073709551616,256]]]' >bad
"$bin" serialize bad >control
test "$(cat control)" = '0 1 R 18446744073709551616 256'
reject validate control
cp requests bad
printf '\001' | dd of=bad bs=1 seek=559 conv=notrunc 2>/dev/null
reject gather bad endpoint.txt probes.txt targets
sed '1s/status 0/status 1/' endpoint.txt >bad
reject gather requests bad probes.txt targets
for edit in '1d' '1s/^[0-9]*/1/' '1s/ R / W /' 's/ 132$/ 256/' '1s/$/ 0/'; do
    sed "$edit" probes.txt >bad
    reject gather requests endpoint.txt bad targets
done
for edit in 's/++i/--i/' 's/0xFF/0x7F/' 's/buf, buf, 8/buf, buf, 7/' 's/<< 8/<< 9/' \
            's/i - 1/i - 0/' 's/len <= 8/len <= 9/' 's/write_ram(mpz_/write_ram(old_/' \
            's/mpz_clear(byte);//' 's/void write_mem/void other/'; do
    sed "$edit" runtime.c.in >bad
    reject instrument bad "$here/Observer.c.in"
done
cat runtime.c.in runtime.c.in >bad
reject instrument bad "$here/Observer.c.in"
echo 'Matched RAM observer, paired probes, canonical memory, spans, Lean source and ten edits.'
if [ "${RAM_CHECK_LEAN:-0}" = 1 ]; then
    # The unmodified runner checks the population as well as all bytes.
    # Repeat short rows to reach 4,180 children and 8,666 events.
    awk 'BEGIN {
        for (i=0; i<4180; ++i)
            print i, (i<306 ? "3 R 2 0 R 1 0 R 0 0" : "2 W 0 7 W 1 8")
    }' >large
    "$bin" proof large "$here/Rows.lean.in" >proof
    tail -n+3 proof >ConcreteRamRows.lean
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    for name in ConcreteRam ConcreteRamRead ConcreteRamWrite ConcreteRamBlocks ConcreteRamRows; do
        if [ "$name" != ConcreteRamRows ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
    echo accepted >expected
    for mode do
        "$bin" "$mode" large >"$mode"
        echo rejected >>expected
    done
    lean -j1 -s131072 -DwarningAsError=true --run "$here/../ConcreteRamRunner.lean" large "$@" >actual
    cmp expected actual
    echo 'Lean accepted the synthetic population and rejected all ten edits.'
fi
