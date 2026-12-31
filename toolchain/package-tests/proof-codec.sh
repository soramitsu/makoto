# examples/codec: every goal is proved, its modules are released as a library,
# and the bytes in the other order is refused.
. "$here/lib-proof.sh"
example_library codec codec wire
example_defect codec codec '(b[0] as u16) | ((b[1] as u16) << 8)' '(b[1] as u16) | ((b[0] as u16) << 8)'
