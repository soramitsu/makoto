#!/bin/sh
# The walk and 30-deep inventories come from verified S0 releases, exported
# with export_statement_syntax and makoto-claims extract.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-body-walk.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/block" <<'MKT'
fn walk(x: usize) -> usize {
    let mut rest = x;
    while rest > 0
        decreases rest
    {
        if rest == 1 { rest = 0; }
        else { rest = rest - 1; }
    }
    if x == 0 { return x; }
    assert rest == 0;
    return rest;
}
fn main() {}
MKT
matched() {
    "$derive" inventory-full "$1" > "$work/out"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/out")
    else
        hash=$(shasum -a 256 < "$work/out")
    fi
    test "${hash%% *}" = "$2"
}
rejected() {
    rc=0
    "$derive" inventory-full "$1" > "$work/out" 2> "$work/log" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -F "$2" "$work/log" > /dev/null
}
changed() {
    sed "$1" "$work/block" > "$work/change"
    rejected "$work/change" "Cannot establish main::walk#$2"
}
matched "$work/block" cf518569d0d2b854adb6160671e7f4f0fc4228381dc916f899ad8c4c8bbef2ec
changed 's/decreases rest/decreases x/' s1.termination.1
changed 's/rest = rest - 1/rest = rest - 3/' s6.overflow.1
changed 's/assert rest == 0/assert rest != 0/' s11.assert.1
changed 's/rest = 0/rest = 1/' s1.termination.1
changed 's/if x == 0 { return x; }/if x == 0 { return x; } else { rest = 1; }/' s12.assert.1

nested() {
    {
        echo 'fn nested(x: usize) -> usize {'
        i=0
        while [ "$i" -lt "$1" ]; do
            echo 'if x == 0 {'
            i=$((i + 1))
        done
        echo 'return x;'
        while [ "$i" -gt 0 ]; do
            echo '}'
            i=$((i - 1))
        done
        echo 'assert x == x;'
        echo 'return x;'
        echo '}'
        echo 'fn main() {}'
    } > "$work/nested"
}
nested 30
matched "$work/nested" 4c199551da5fcbd4881e42fae6e63ab1829b174ff137cebaf2ff2d51d45ab464

# These last two inputs exceed S0's expression nesting limit. Compare the
# standalone walker's prior limit of 48 blocks, including the outer block.
nested 47
matched "$work/nested" e36ef6ce63dc7dcae244c46bbc21ef3f1a47c7633ce3ccd4c39efcf0378f272f
nested 48
rejected "$work/nested" 'Cannot translate body main::nested'
echo 'Matched two S0 inventories, rejected five false claims and preserved the standalone depth limit.'
