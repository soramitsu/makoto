#!/bin/sh
# Keep the wire libraries and all companions unchanged. The second
# closure includes the first, as it does for its downstream clients.
set -eu
seed=$1
checked=$2
package=$3
catalog=$4
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checked-prost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
app=$work/client
mkdir -p "$app/src"
for name in prost kasumi_proto; do
    mkdir "$work/$name"
    cp -R "$catalog/$name/Kamotsu.toml" "$catalog/$name/src" "$work/$name/"
done
cat > "$app/Kamotsu.toml" <<'TOML'
[package]
name = "wire_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
[dependencies]
prost = { path = "../prost" }
kasumi_proto = { path = "../kasumi_proto" }
TOML
cat > "$app/src/main.mkt" <<'MKT'
use prost::Span;
use prost::WireError;
use kasumi_grpc::FrameError;
fn main() uses alloc {
    let mut message: Vec<u8> = vec_new();
    let ok: Result<(), AllocError> = kasumi_proto::push_string_pair(&mut message, b"d", b"x");
    assert is_ok(ok);
    assert message.len() == 6 && message[0] == 10 && message[3] == 18 && message[5] == 120;
    let mut packet: Vec<u8> = vec_new();
    let framed: Result<(), AllocError> = kasumi_grpc::push_frame_header(&mut packet, message.len());
    assert is_ok(framed);
    let room: bool = vec_try_reserve(&mut packet, message.len());
    assert room;
    vec_extend_from_slice(&mut packet, &message);
    let span: Result<Span, FrameError> = kasumi_grpc::read_frame(&packet, 0, packet.len(), 16);
    match span {
        Ok(s) => { assert s.start == 5 && s.end == 11; }
        Err(_) => { assert false; }
    }
    let short: Result<Span, FrameError> = kasumi_grpc::read_frame(&packet, 0, 10, 16);
    match short {
        Ok(_) => { assert false; }
        Err(e) => { assert e == FrameError::Incomplete; }
    }
    let inputs: [u8; 5] = [10,1,123,10,0];
    let items: Result<usize, WireError> = kasumi_proto::decode_repeated_bytes(&inputs, 0, 5, true);
    match items {
        Ok(n) => { assert n == 2; }
        Err(_) => { assert false; }
    }
    let bad: Result<usize, WireError> = kasumi_proto::decode_repeated_bytes(b"\x08\x01", 0, 2, true);
    match bad {
        Ok(_) => { assert false; }
        Err(e) => { assert e == WireError::WireType; }
    }
    let mut pos: usize = 0;
    let invalid: Result<u64, WireError> = prost::read_varint(b"\x80\x00", 2, &mut pos, true);
    match invalid {
        Ok(_) => { assert false; }
        Err(e) => { assert e == WireError::NonCanonical && pos == 0; }
    }
    let valid: Result<u64, WireError> = prost::read_varint(b"\x80\x00", 2, &mut pos, false);
    match valid {
        Ok(v) => { assert v == 0 && pos == 2; }
        Err(_) => { assert false; }
    }
    assert prost::utf8_valid(b"\xe3\x81\x82", 0, 3);
    assert !prost::utf8_valid(b"\xe3\x81", 0, 2);
}
MKT
"$package" lock "$app" > "$work/client.lock"
"$package" locked "$app" "$work/client.lock" > "$work/client.mkt"
for tool in "$seed" "$checked"; do
    "$tool" < "$work/client.mkt" > "$work/client.c"
    cc -std=c11 -O0 -Werror=return-type "$work/client.c" -o "$work/client.bin"
    "$work/client.bin"
done
printf '%s\n' 'makoto-seed/1 sha256:97c993f234a767d922f110325305a4b2bf7bb4fdd40e1b74c660f853d8a96e39' > "$work/prost.lock"
printf '%s\n' 'makoto-seed/1 sha256:9a691c0371d3e678e899d76720e1f80920c7aa99ac681764ea83e2869b909726' > "$work/kasumi_proto.lock"
for name in prost kasumi_proto; do
    count=121
    if [ "$name" = kasumi_proto ]; then count=228; fi
    "$package" locked "$work/$name" "$work/$name.lock" > "$work/library.mkt"
    [ "$(grep -c '^example ' "$work/library.mkt")" = "$count" ]
    "$checked" < "$work/library.mkt" > "$work/library.c"
    [ "$(grep -c '^m_bool admitted=' "$work/library.c")" = "$count" ]
    grep -q '^f_[0-9]*_round_trips_hold_at_the_limits();' "$work/library.c"
    cc -std=c11 -O0 -Werror=return-type -DMAKOTO_TEST "$work/library.c" -o "$work/contract-tests"
    "$work/contract-tests"
done
echo 'Locked wire client passed in both modes. The original round-trip test and 121 prost / 228 combined checked examples passed.'
