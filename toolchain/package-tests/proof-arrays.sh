# Three writes at the end of an array of 65535 bytes, computed by a recursive
# function. The evidence has no weights, and adding some is refused.
. "$here/lib-proof.sh"
one_module buffers buffers << 'END'
#[derive(Copy)]
struct Buffer { bytes: [u8; 65535] }

spec fn last_byte(s: Buffer, left: int) -> int
    requires 0 <= left && left <= 3
    decreases left
{
    if left == 0 { s.bytes[65534] as int }
    else {
        last_byte(Buffer { bytes: s.bytes.update(65535 - left, 17u8) }, left - 1)
    }
}
fn check_bytes() {
    assert last_byte(Buffer { bytes: [5u8; 65535] }, 3) == 17;
}
END
native_release buffers buffers
id='window::check_bytes#s0.assert.1'
evidence_has "$id" '.translation "computed"'
with_evidence 'with weights' "$id" 'push .weights [1]'
once buffers/src/window.mkt '}, 3) == 17' '}, 3) == 5'
json --package buffers check
brief
