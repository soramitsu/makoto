#!/bin/sh
# Fast source-mutation and digest checks, independent of Lean and Iroha.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
. "$root/formal/lean/audit/Norito/checksum/run.sh"
checksum_build
cat > "$work/literal.rs" <<'RS'
const CRC_POLY: u16 = 0x10_21;
const CRC_INIT: u16 = 0xFFFF;
fn crc16(tag: &str, body: &str) -> u16 {
    let mut crc = CRC_INIT; // Model seed
    for byte in tag.as_bytes().iter().copied().chain(Some(b':'))
        .chain(body.as_bytes().iter().copied()) {
        crc ^= (byte as u16) << 8;
        for _ in 0..8 {
            if (crc & 0x8000) != 0 { crc = (crc << 1) ^ CRC_POLY; }
            else { crc <<= 1; }
        }
    }
    /* Final value */ crc
}
RS
checksum_read rust "$work/literal.rs"
for edit in 's/0x10_21/0x10_20/' 's/FFFF/FFFE/' '1p' '2d' 's/fn crc16/fn crc160/' \
    's/tag.as_bytes/body.as_bytes/' "s/b':'/b'-'/" 's/<< 8/<< 7/' 's/0\.\.8/0..7/' \
    's/0x8000/0x4000/' 's/crc <<= 1/crc <<= 2/' 's/\^ CRC_POLY/^ CRC_INIT/' "\$d"; do
    sed "$edit" "$work/literal.rs" > "$work/bad"
    if checksum_read rust "$work/bad" > "$work/out" 2> "$work/err" || [ -s "$work/out" ]; then
        echo "accepted a changed CRC-16 source after $edit" >&2
        exit 1
    fi
done
printf abc > "$work/bytes"
cat > "$work/expected" <<'JSON'
{"contract": "frame::checksum", "definitions_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "ofuda_definitions": "sha256:4e79e3904a2e6f2da57c7f1a2cf041b3f4b3a1ed8f89caf587431c2e5898c301", "theorem": "Norito.Crc64Contract.checksum_correct"}
JSON
checksum_read definitions "$work/bytes" > "$work/actual"
cmp "$work/expected" "$work/actual"
echo 'Rejected 13 changed sources and matched both definition digests.'
