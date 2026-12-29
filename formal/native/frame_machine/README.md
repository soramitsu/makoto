# Executing a linked ARM64 word

The frame and literal observers share this decoder and the
[typed expression arena](../word_terms/). See
[the interface](src/frame_machine.spec.mkt) for the register indices and
event fields. An unsupported instruction or a missing operand leaves the
trace unproved. The decoder refuses writes to saved SIMD lanes even if a
later call would otherwise hide the change.

The caller interprets each returned memory or call event under the specific
ABI of the checked entry point. Private stack locations use a 4096-byte
window and retain the complete spill and its byte lanes. A reload rejects
mixed origins, out-of-frame accesses and uninitialized lanes.

Run `formal/native/frame_trace/test.sh` and
`formal/native/release/literal_machine/test.sh` to exercise the decoder in
its two observers. Replaying a release also requires the exact linked
image and its checked Core.
