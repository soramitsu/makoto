# A small copy of the undo history of examples/0.2/kvstore: a recursion over a
# linked list whose measure is a member of the records, which an invariant
# orders. Then a call and measures that do not decrease, whose definition is
# not admitted, and false assertions about the definition that is.
. "$here/lib-linked.sh"
cat > spec << 'END'
pub struct Node {
    tail: Option<Box<Node>>,
    depth: u64,
} invariant |n| match n.tail {
    Some(r) => r.depth < n.depth,
    None => true,
}

pub spec fn depth_of(u: Option<Box<Node>>) -> int {
    match u {
        Some(n) => n.depth + 1,
        None => 0,
    }
}

pub spec fn replay(m: int, u: Option<Box<Node>>) -> int
    decreases depth_of(u)
{
    match u {
        None => m,
        Some(n) => replay(m, n.tail),
    }
}
END
cat > check << 'END'
fn check(u: Option<Box<Node>>) {
    match u {
        Some(n) => {
            assert depth_of(n.tail) < depth_of(Some(n));
        }
        None => {
            assert depth_of(None) == 0;
        }
    }
    assert replay(7, None) == 7;
}
END
released_history first check spec
zero_weights first 'history::replay#d.termination.1' makoto-linear/4 thin

try=0
edited() { # FILE TEXT NEW_TEXT
    try=$((try + 1))
    note "$2 becomes $3"
    cp spec changed.spec
    cp check changed.check
    once "changed.$1" "$2" "$3"
    stays_open "changed$try" changed.check changed.spec
}
edited spec 'replay(m, n.tail)' 'replay(m, u)'
edited spec 'r.depth < n.depth' 'r.depth <= n.depth'
edited spec 'n.depth + 1' 'n.depth + 0'
edited check ' < depth_of' ' >= depth_of'
edited check '== 0' '== 1'
edited check '== 7' '== 8'
