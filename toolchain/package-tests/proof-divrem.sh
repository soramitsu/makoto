# examples/divrem: every goal is proved, its modules are released as a library,
# and a quotient without its guard is refused.
. "$here/lib-proof.sh"
example_library divrem divrem
example_defect divrem divrem '    if x == i32::MIN && y == -1 {
        return None;
    }
' ''
