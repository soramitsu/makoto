# examples/mask: bits are toggled, and a toggle that only sets them.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through mask
note 'Or in the place of exclusive or'
example mask sets
once sets/src/mask.mkt 'x ^ m' 'x | m'
refuse sets mask 'mask::toggle#s1.postcondition.1'
