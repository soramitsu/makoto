#!/bin/sh
# Both sets of observers were captured from compiled C with the original
# callback renderer. Use small declarations to check the insertion points.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/top_probes
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
f=$here/fixtures
abi=$here/abi.json
check() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
refuse() {
    rc=0
    "$bin" "$@" >partial 2>log || rc=$?
    test "$rc" = 1
    test ! -s partial
    grep -qx 'invalid top-level Arm probe' log
}
"$bin" runtime "$abi" >runtime.json
jq -e 'length==12' runtime.json >/dev/null
sed 's/zInterruptReq/zBadReq/' "$abi" >bad
refuse runtime bad
for profile in generated corrected; do
    trace=$f/$profile.txt
    "$bin" witnesses "$abi" "$profile" "$trace" >actual
    jq -jr '.[0]' actual >source
    "$bin" wrong-payload source >false
    "$bin" instrument "$abi" "$profile" "$f/signatures.json" "$f/spans.json" \
        "$f/procedures.c" probe.c >metadata
    jq . metadata >formatted
    check formatted ce41e3cd8905d2685c84bec6d6a1f9d8c54c6310e96d6c5054019b9d21ca3c49
    if [ "$profile" = generated ]; then
        n=10
        check source ede7553aadcd36608e4b292f5da3aea9df6516c82b230fdeea2247ed6612aff5
        check false 121761e994b5bc88182f44fd97316ed6d3dce663fc061f8799e7b75ee91357d1
        check probe.c a5b3ac664617b8598907b2036b62c451dc6d56264ed1eb64f91a65fe40e9b7db
        refuse witnesses "$abi" corrected "$trace"
    else
        n=11
        check source 0ed17d63a4b804dee0b1ad217221c09267011b03c8382856c28a6216a964e62f
        check false 107b8e096ea897af769f9af8a817c8827d203170d5854b3f0435414f4ab6ff6a
        check probe.c bb715d45335077017894259cdd0e57ea0ba45e6d5b4edce4dadc579599e263cc
        refuse witnesses "$abi" generated "$trace"
    fi
    jq -e --argjson n "$n" '.[1]==[range($n)|"Paths.native"+tostring]' actual >/dev/null
    refuse instrument "$abi" "$profile" "$f/signatures.json" "$f/spans.json" "$f/procedures.c" probe.c
    mv probe.c "$profile.c"
    for edit in '1d' '1s/begin 0/begin 1/' 's/event Halted/event step_model/' \
                's/event Halted/event Other/' 's/event Halted/event Halted bad/' \
                's/attempt -1/attempt/' 's/escape 5 0/end 5 0/' 's/escape 5 0/escape 5/' "\$d"; do
        sed "$edit" "$trace" >bad
        refuse witnesses "$abi" "$profile" bad
    done
    sed 's/AArch64_TakePhysicalSErrorException/Other/g' source >bad
    refuse wrong-payload bad
done
for edit in 'del(.Halted)' '.ThisInstrAddr="void zThisInstrAddr(unit x)"' \
            '.EDSCR_write="unit zEDSCR_write(int arg0)"'; do
    jq "$edit" "$f/signatures.json" >bad
    refuse patches "$abi" generated bad
done
for edit in 'del(.zstep_model)' '.zstep_model=[0,1]' '.zstep_model=[0,999999]'; do
    jq "$edit" "$f/spans.json" >bad
    refuse instrument "$abi" corrected "$f/signatures.json" bad "$f/procedures.c" absent
    test ! -e absent
done
echo 'Checked 41 callbacks, 14 wrapper spans, 21 claims and both false payloads.'
