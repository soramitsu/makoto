#!/bin/sh
# Fast source-mutation and digest checks, independent of Lean and Iroha.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
. "$root/formal/lean/audit/Norito/checksum/run.sh"
checksum_build
# Exercise the real Makoto implementation and both branches of the
# reader. The external Iroha audit always requires the other digest.
fixture=$checker/fixture.mkt
mkdir -p "$work/fixture/src"
cp "$checker/Kamotsu.toml" "$work/fixture/"
cp "$fixture" "$work/fixture/src/main.mkt"
"${KAMOTSU:-kamotsu}" --package "$work/fixture" test --native
checksum_read fixture "$fixture"
reject_source() {
    rc=0
    checksum_read "$1" "$2" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$work/out" ] || [ ! -s "$work/err" ]; then
        echo "incorrect CRC-16 refusal for $3" >&2
        exit 1
    fi
}
reject_source rust "$fixture" 'Makoto fixture in external mode'
grep -Fxq 'Rust crc16 update differs from the verified recurrence' "$work/err"
for edit in 's/0x10_21/0x10_20/' 's/FFFF/FFFE/' '1p' '2d' 's/fn crc16/fn crc160/' \
    's/tag\[i\]/body[i]/' 's/58u8/45u8/' 's/<< 8/<< 7/' 's/0usize\.\.8/0usize..7/' \
    's/0x8000/0x4000/' 's/<<% 1/<<% 2/' 's/\^ CRC_POLY/^ CRC_INIT/' '/Final register/,$d'; do
    sed "$edit" "$fixture" > "$work/bad"
    if cmp -s "$work/bad" "$fixture"; then
        echo "edit did not change the fixture: $edit" >&2
        exit 1
    fi
    reject_source fixture "$work/bad" "$edit"
done
printf abc > "$work/bytes"
cat > "$work/expected" <<'JSON'
{"contract": "frame::checksum", "definitions_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "ofuda_definitions": "sha256:4e79e3904a2e6f2da57c7f1a2cf041b3f4b3a1ed8f89caf587431c2e5898c301", "theorem": "Norito.Crc64Contract.checksum_correct"}
JSON
checksum_read definitions "$work/bytes" > "$work/actual"
cmp "$work/expected" "$work/actual"
echo 'Rejected 13 changed sources and matched both definition digests.'
