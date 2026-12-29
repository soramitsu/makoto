#!/bin/sh
# S0's independent identity export includes the use of the saved local
# before either slice bound. A computed operand already has a name.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-body-order.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
cat > "$work/local" <<'MKT'
fn count(bytes: &[u8]) -> usize {
    return bytes.len();
}

fn check(bytes: &[u8], n: usize, index: usize) -> bool {
    if n == 0 || n > bytes.len() { return false; }
    if index != count(&bytes[0..n-1]) { return false; }
    return bytes[n-1] == 0;
}
fn main() {}
MKT
sed 's/index != count/(index) != count/' "$work/local" > "$work/group"
sed 's/index != count/index + 0 != count/' "$work/local" > "$work/temporary"
sed 's/count(\&bytes\[0\.\.n-1\])/count(\&bytes)/' "$work/local" > "$work/plain"
sed 's/bytes\[n-1\] ==/bytes[n] ==/' "$work/local" > "$work/false"
check() {
    "$derive" inventory-full "$work/$1" > "$work/inventory"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/inventory")
    else
        hash=$(shasum -a 256 < "$work/inventory")
    fi
    test "${hash%% *}" = "$2"
}
check local 1f63246b926940f24911b36b7ff03aed302b26fb1a93cea788414472af8de2f5
check group 1f63246b926940f24911b36b7ff03aed302b26fb1a93cea788414472af8de2f5
check temporary d1f3912a0089b4a180382f177ce751c09e1c3f67696d4922412a7a8dd3df76f2
check plain 45836405c0ecdae65b2a246a076e9a98c784d6ff3dbc98cfbdbb5d26e7844d88
rc=0
"$derive" inventory-full "$work/false" > "$work/out" 2> "$work/err" || rc=$?
test "$rc" = 1
test ! -s "$work/out"
grep -Fxq 'Cannot establish main::check#s15.bounds.1' "$work/err"
echo 'Reproduced both local snapshots, the computed value and the plain call. The out-of-range read stayed open.'
