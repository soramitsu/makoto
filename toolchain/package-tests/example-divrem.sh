# examples/divrem: division and remainder of i32, and a quotient without the
# case that has no result.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through divrem
note 'Without the guard for i32::MIN / -1'
example divrem unguarded
once unguarded/src/divrem.mkt '    if x == i32::MIN && y == -1 {
        return None;
    }
' ''
refuse unguarded divrem 'divrem::quot#s4.div_zero.1'
