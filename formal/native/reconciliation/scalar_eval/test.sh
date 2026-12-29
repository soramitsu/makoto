#!/bin/sh
# The output hash comes from the independent interpreter used before the port.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM

build() {
    mkdir "$dir/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2
    printf '%s/%s/target/debug/%s\n' "$dir" "$1" "$1"
}
absolute() {
    printf '%s/%s\n' "$(CDPATH='' cd -- "$(dirname "$1")" && pwd)" "$(basename "$1")"
}
if test "$#" = 0; then bin=$(build scalar_eval); else bin=$(absolute "$1"); fi
if test -n "${SCALAR_SAMPLES:-}"; then samples=$(absolute "$SCALAR_SAMPLES")
else samples=$(build scalar_samples)
fi
if test -n "${LEAN_BIN:-}"; then
    LEAN_BIN=$(CDPATH='' cd -- "$LEAN_BIN" && pwd)
    if test -n "${SCALAR_ROWS:-}"; then rows=$(absolute "$SCALAR_ROWS")
    else rows=$(build scalar_rows)
    fi
fi
cd "$dir"
enums=$here/../scalar_samples/enums.json
jq -c . "$here/fixtures/programs.json" >programs.json
jq -c 'map(.[0:2])' programs.json >targets.json
"$samples" inputs targets.json >inputs.bin
"$bin" programs.json "$enums" inputs.bin >result
test "$(shasum -a 256 result | cut -c1-64)" = 8dbf83469b8402c8fd674609114f2eadb0e6a7a01986ba7f342f837453f9e8d2
dd if=result of=outputs.bin bs=52224 count=19 2>/dev/null
tail -c +992257 result | jq -e 'length == 19 and ([.[][]] | add == 19776)' >/dev/null

reject() {
    rc=0
    "$bin" "$1" "$2" "$3" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test "$(cat err)" = 'invalid scalar program, arguments or state' || exit 1
}
# Each projection executes a single damaged first program.
dd if=inputs.bin of=first.bin bs=67584 count=1 2>/dev/null
bad() {
    jq -c --argjson cmd "$1" '.[0:1] | .[0][2] = [$cmd]' programs.json >bad.json
    reject bad.json "$enums" first.bin
}
bad '["call",0,"zR_read",[15]]'
bad '["call",0,"zX_set",[32,64,1]]'
bad '["call",0,"zX_read",[30,17]]'
bad '["call",0,"zAddWithCarry",[["Bit",1],["Bit",0],2]]'
bad '["call",0,"zShift",[["Bit",1],4,0,0]]'
bad '["call",0,"zSignedSatQ",[1,0]]'
bad '["call",0,"zExtendReg",[0,8,0,32]]'
bad '["call",0,"zMissing",[]]'
bad '["call",0,"assert",[0]]'
bad '["branch",2,[],[]]'
bad '["loop",0,0,4,0,[0],[],[0]]'
bad '["read",0,"zPSTATE.zH"]'
bad '["write","zPSTATE.zN",["reply",0]]'
bad '["write","zPSTATE.zN",["DIV",1,0]]'
bad '["write","zPSTATE.zN",["wireDiv",1,0]]'
bad '["write","zPSTATE.zN",["with",0,1,0,4]]'
bad '["write","zPSTATE.zN",["ZeroExtend",1,129]]'
bad '["write","zPSTATE.zN","missing"]'
bad '["write","zPSTATE.zN",["zIsZero",1]]'
bad '["unknown",0,0]'
reject programs.json "$enums" first.bin
reject programs.json programs.json inputs.bin
# A change in the final frame must suppress output for earlier targets as well.
for pos in 1284095 1283744; do
    cp inputs.bin bad.bin
    printf '\001' | dd of=bad.bin bs=1 seek="$pos" conv=notrunc 2>/dev/null
    reject programs.json "$enums" bad.bin
done
echo 'Checked 3,648 scalar states, 19,776 dynamic events and 24 invalid inputs.'

if test -n "${LEAN_BIN:-}"; then
    export PATH="$LEAN_BIN:$PATH" LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
    "$rows" programs.json >ConcreteScalarRows.lean
    for mod in Words Bank Machine Eval Frame Rows; do
        file=ConcreteScalar$mod
        if test "$mod" != Rows; then cp "$here/../$file.lean" .; fi
        "$LEAN_BIN/lean" -j1 -s131072 -DwarningAsError=true -o "$file.olean" "$file.lean"
        "$LEAN_BIN/leanchecker" "$file"
    done
    run() {
        "$LEAN_BIN/lean" -j1 -s131072 --run "$here/../ConcreteScalarRunner.lean"
    }
    test "$(run)" = '3648 states matched'
    # Flip the lowest PC bit in the first frame.
    value=$(od -An -tu1 -N1 outputs.bin)
    printf "\\$(printf '%03o' "$((value ^ 1))")" | dd of=outputs.bin bs=1 count=1 conv=notrunc 2>/dev/null
    if run >wrong.log 2>&1; then exit 1; fi
    grep -q 'target 0 case 0' wrong.log
fi
