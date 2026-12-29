#!/bin/sh
# Fixed precision width belongs to the array. Its elements must retain
# their signs and full integer values across array copies and Some arms.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-array.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
mod ranges;
use ranges::difference;
use ranges::endpoints;
fn main() -> u8 {
    let a: [BigInt;2] = [-340282366920938463463374607431768211457,340282366920938463463374607431768211458];
    let b: [BigInt;2] = [340282366920938463463374607431768211458,-1];
    let copy: [BigInt;2] = a;
    if copy != a { return 1; }
    if copy == b { return 2; }
    if endpoints(a) != Some([-340282366920938463463374607431768211457,340282366920938463463374607431768211458]) { return 3; }
    if endpoints(a) == Some([-340282366920938463463374607431768211458,340282366920938463463374607431768211458]) { return 4; }
    if endpoints(b) != None { return 5; }
    if difference(a) != Some(680564733841876926926749214863536422915) { return 6; }
    if difference(b) != None { return 7; }
    0
}
#file ranges
pub fn endpoints(a: [BigInt;2]) -> Option<[BigInt;2]> {
    if a[0] > a[1] { return None; }
    Some([a[0],a[1]])
}
pub fn difference(a: [BigInt;2]) -> Option<BigInt> {
    let pair = endpoints(a)?;
    Some(pair[1]-pair[0])
}
#spec ranges
pub fn endpoints(a: [BigInt;2]) -> Option<[BigInt;2]>
    ensures match result {
        Some(pair) => a[0] <= a[1] && pair[0] == a[0] && pair[1] == a[1],
        None => a[0] > a[1],
    };
pub fn difference(a: [BigInt;2]) -> Option<BigInt>
    ensures match result {
        Some(n) => a[0] <= a[1] && n == a[1]-a[0],
        None => a[0] > a[1],
    };
example endpoints([-9,-4]) admits Some([-9,-4]);
example endpoints([5,1]) admits None;
example endpoints([-1,0]) forbids None;
example endpoints([-1,0]) forbids Some([-1,1]);
example endpoints([1,340282366920938463463374607431768211458]) admits Some([1,340282366920938463463374607431768211458]);
MKT
compile() {
    "$tool" < "$1" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/main"
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/code.c" -o "$tmp/tests"
}
for tool do
    compile "$tmp/input"
    "$tmp/main"
    "$tmp/tests"
done
test "$(grep -c 'm_bool admitted=' "$tmp/code.c")" = 5
for change in 's/admits Some(\[-9,-4\])/admits Some([-9,-3])/' 's/forbids None/admits None/' 's/admits Some(\[1,340282366920938463463374607431768211458\])/admits Some([1,340282366920938463463374607431768211457])/'
do
    sed "$change" "$tmp/input" > "$tmp/changed"
    compile "$tmp/changed"
    if "$tmp/tests" >/dev/null 2>&1; then exit 1; fi
done
for change in 's/let copy: \[BigInt;2\]/let copy: [BigInt;1]/' 's/Some(\[a\[0\],a\[1\]\])/Some([a[0]])/' 's/let pair =/let pair: [BigInt;1] =/' 's/admits Some(\[-9,-4\])/admits Some([-9])/' 's/admits Some(\[-9,-4\])/admits Some([-9,true])/' 's/admits Some(\[-9,-4\])/admits Some([-9,a])/'
do
    sed "$change" "$tmp/input" > "$tmp/changed"
    if "$tool" < "$tmp/changed" > /dev/null 2>&1; then exit 1; fi
done
echo 'BigInt arrays passed seven direct comparisons, five proposals, three changed results and six invalid programs.'
