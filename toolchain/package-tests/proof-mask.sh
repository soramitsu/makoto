# examples/mask: every goal is proved, its modules are released as a library,
# and another operator is refused.
. "$here/lib-proof.sh"
example_library mask mask
example_defect mask mask 'x ^ m' 'x | m'
