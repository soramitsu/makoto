# examples/codec: a number of 16 bits as two bytes, and a decoder that swaps
# them, whose script for the postcondition is stale.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through codec
grep -E '"(codec::decode_encode#d\.lemma\.1|codec::encode_decode#d\.lemma\.1|wire::round_trip#s5\.postcondition\.1)"' codec/Kamotsu.lock | record 'both lemmas and the caller are proved'
note 'The bytes in the other order'
example codec swapped
once swapped/src/codec.mkt '(b[0] as u16) | ((b[1] as u16) << 8)' '(b[1] as u16) | ((b[0] as u16) << 8)'
refuse swapped codec 'codec::decode#s8.postcondition.1'
must cmp swapped/proofs/codec/decode.proof "$root/examples/codec/proofs/codec/decode.proof"
