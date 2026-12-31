# examples/fill: every goal is proved, its modules are released as a library,
# and one write too many is refused.
. "$here/lib-proof.sh"
example_library fill buffer
example_defect fill buffer 'while i < hi
' 'while i <= hi
'
