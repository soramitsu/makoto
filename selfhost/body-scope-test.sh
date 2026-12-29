#!/bin/sh
# The three statement digests come from S0 native releases, independently
# verified and exported with export_statement_syntax and makoto-claims.
# The final active binding needs distinct versions in both branches.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-body-scope.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
frame() {
    count=$1
    {
        echo 'fn check_scope(x: usize) -> usize {'
        n=2
        while [ "$n" -lt "$count" ]; do
            printf '    let binding%s = x;\n' "$n"
            n=$((n + 1))
        done
        echo '    let mut value = x;'
        echo '    if x == 0 { value = x; } else { value = x; }'
        echo '    assert value == x;'
        echo '    return value;'
        echo '}'
        echo 'fn main() {}'
    } > "$work/frame"
}
matched() {
    "$derive" inventory-full "$work/frame" > "$work/out"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/out")
    else
        hash=$(shasum -a 256 < "$work/out")
    fi
    test "${hash%% *}" = "$1"
}
accepted() {
    frame "$1"
    matched "$2"
}
refused() {
    status=0
    "$derive" inventory-full "$work/frame" > "$work/out" 2> "$work/log" || status=$?
    test "$status" = 1
    test ! -s "$work/out"
    grep -F "$1" "$work/log" > /dev/null
}
accepted 40 ec31d5fdc3266a612f782fa4cc430e9b3fbf69e46ee487b10c227c432db440bb
accepted 64 0eaaa67e85c5a36c8fa51eed7f9610e7606152d29949501701529455920b5c89
cp "$work/frame" "$work/full"
for change in 's/else { value = x;/else { value = 0;/' \
    's/if x == 0 { value = x;/if x == 0 { value = 1;/' \
    's/assert value == x/assert value != x/'
do
    sed "$change" "$work/full" > "$work/frame"
    refused 'Cannot establish main::check_scope#s67.assert.1'
done
# With 64 live bindings the final loop measure must resolve against
# the expanded context, past the end of the proposal argument table.
frame 64
sed -e 's/    if x == 0 .*/    while value > 0\
        decreases value\
    {\
        value = value - 1;\
    }/' -e 's/assert value == x/assert value == 0/' "$work/frame" > "$work/loop"
cp "$work/loop" "$work/frame"
matched c65480d8136f2db88d69e31758cc6b60b16923b7bb6ad06bdfce602b218087b8
sed 's/decreases value/decreases x/' "$work/loop" > "$work/frame"
refused 'Cannot establish main::check_scope#s63.termination.1'
frame 65
refused 'Cannot translate body main::check_scope'
echo "Matched three S0 scope inventories, rejected four false claims and refused a 65th binding."
