#!/bin/sh
# The S0 release of count_up has five obligations. The indexed measure
# contributes one bounds check before the loop body and one after it.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-loop-index.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/source" <<'MKT'
fn count_up(count: &[u64; 2]) -> u64 {
    let mut i: u64 = 0;
    while i < count[0]
        decreases count[0] - i
    { i += 1; }
    return i;
}
fn main() {}
MKT
"$derive" inventory-full "$work/source" > "$work/out"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/out")
else
    hash=$(shasum -a 256 < "$work/out")
fi
test "${hash%% *}" = e56db589ce196f94c862489bd9579d964722619b4ff93681baa013cbc1c87724
rejected() {
    sed "$1" "$work/source" > "$work/edit"
    rc=0
    "$derive" inventory-full "$work/edit" > "$work/out" 2> "$work/log" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -F "Cannot establish main::count_up#s1.$2" "$work/log" > /dev/null
}
rejected 's/decreases count\[0\]/decreases count[2]/' spec_wf.1
rejected 's/decreases count\[0\] - i/decreases count[0]/' termination.1
echo 'Matched five S0 loop obligations and refused an out-of-range read and a constant measure.'
