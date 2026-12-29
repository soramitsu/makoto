#!/bin/sh
# The original reader supplied these independent byte and schedule digests.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/register_fields
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
refuse() {
    rc=0
    "$bin" "$@" >partial 2>err || rc=$?
    test "$rc" = 1
    test ! -s partial
    test "$(cat err)" = 'invalid Arm bitfield evidence'
}
cp "$here/tests/layouts.json" rows
cp "$here/tests/model.c.in" model
src=$here/register_trial.c.in
"$bin" table rows >table.lean
"$bin" driver rows "$src" >driver.c
"$bin" inputs rows >inputs.bin
"$bin" expected rows >expected.bin
test "$(digest table.lean)" = 1ecea80511ec0876d572f8c07c7f519a25e4f2299fbb47bcfd031b579a15e10a
test "$(digest driver.c)" = 2cd363fac5e3fb3738be7a6b482fb73bb01b811f1b7ab11f46384d3b5ca6ae14
test "$(digest inputs.bin)" = 78a4ee2500cb1e0d4576f38d05787e6b8d0ee100c922d1c638845d03b1322b26
test "$(digest expected.bin)" = a69656a25d564d6ce5b459c3f2506acc7b5d6ccc66381a15f670a0d4bab9110d
jq -n '{object:("1"*64),program:("2"*64)}' >build
jq -rj .object build >pin
"$bin" observed rows "$src" expected.bin build pin >record
jq -e --arg outputs "$(digest expected.bin)" --arg inputs "$(digest inputs.bin)" --arg driver "$(digest driver.c)" \
    '.trials == 1060 and .inputs == $inputs and .driver == $driver and .outputs == $outputs' record >/dev/null
cp expected.bin wrong
printf x | dd of=wrong bs=1 seek=31 conv=notrunc 2>/dev/null
refuse observed rows "$src" wrong build pin
for change in '.object="3"*64' '.program="z"*64' '.program="0"*62' '.extra=false'; do
    jq "$change" build >bad
    refuse observed rows "$src" expected.bin bad pin
done
for change in '.z_get_A_low.pieces=[[0,1]]' '.z_get_B_split.pieces=[[0,0],[0,0]]' \
    '.z_get_C_high.pieces=[[128,127]]' '.z_get_C_high.width=64' '.z_update_C_mid.member="other"'; do
    jq "$change" rows >bad
    refuse expected bad
done
# The test uses only the model text. The model is never executed.
jq '{z_update_A_low}' rows >simple
sed -n '/^struct zA z_update_A_low/,/^void model_init/{ /^void model_init/!p; }' model |
    jq -Rs '{z_update_A_low:rtrimstr("\n")}' >bodies
test "$("$bin" check simple bodies)" = ok
"$bin" cells simple bodies model >life
test "$(digest life)" = ed9100959315674283a90ec1cb6f0e2ea8aa02967a8424abb21437f92398025f
sed 's/INT64_C(5)/INT64_C(6)/' bodies >bad
refuse check simple bad
sed 's/zghz34/zghz33/g' bodies >bad
refuse check simple bad
for change in 's/uint64_t zbits/lbits zbits/' 's/^sail_int zghz33;/lbits zghz33;/' \
    '/^  startup_z_/d' '/^  finish_z_/d' 's/^  KILL(lbits)/  CREATE(lbits)/' \
    's/^  CREATE(sail_int)/  CREATE(lbits)/'; do
    sed "$change" model >bad
    refuse cells simple bodies bad
done
printf 'extra(zghz33);\n' >>model
refuse cells simple bodies model
refuse source model
refuse runtime model
refuse fold model
refuse fixed model rows
refuse control model rows
refuse compare rows rows rows
refuse report record
echo 'Matched register driver, 1,060 trials, Lean table, scratch lifetime and mutation controls.'
