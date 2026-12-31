#!/bin/sh
# Check unit slice transitions, scalar record outputs, arrays and option proposals.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-slice-proposals.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
fn main() {}
#file rows
pub fn code(a: u64) -> [u64;2] { [a, 1] }
pub fn toggle(n: u64) -> Option<bool> { Some(n == 0) }
pub fn decoded(k: usize, out: &mut [usize]) { out[0] = k; }
pub fn copy(a: &[i64], out: &mut [i64]) { out[0] = a[0]; }
pub fn fit(a: &[u64], out: &mut [u64], path: &mut [usize]) -> Fit {
    out[0] = a[0];
    path[0] = 0;
    Fit { cost: 1 }
}
pub fn choose(data: &[Vec<u8>], key: usize) -> Option<usize> {
    if key < data.len() { return Some(key); }
    None
}
pub fn pairs(data: &[[usize;2]]) -> usize { data.len() }
pub fn quads(data: &[[usize;4]]) -> usize { data.len() }
pub fn present(data: &[u8]) -> Option<()> {
    if data.len() == 0 { return None; }
    Some(())
}
pub fn measure(data: &[u8]) -> Option<Fit> { Some(Fit { cost: data.len() }) }
#spec rows
#[derive(Copy)]
pub struct Fit { pub cost: usize }
pub fn code(a: u64) -> [u64;2] ensures result[0] == a && result[1] < 16;
example code(8) forbids [8, 16];
example code(8) admits [8, 1];
pub fn toggle(n: u64) -> Option<bool> ensures result == Some(n == 0);
example toggle(1) forbids Some(true);
example toggle(0) admits Some(true);
pub fn decoded(k: usize, out: &mut [usize])
    requires out.len() > 0 && k < 5
    ensures out[0] == k;
example decoded(3, [0] => [3]);
example decoded(3, [2] => [0]) forbids ();
pub fn copy(a: &[i64], out: &mut [i64])
    requires a.len() > 0 && out.len() > 0
    ensures out[0] == a[0];
example copy([-7], [8] => [-7]);
example copy([-1], [3] => [1]) forbids ();
pub fn fit(a: &[u64], out: &mut [u64], path: &mut [usize]) -> Fit
    requires a.len() > 0 && out.len() > 0 && path.len() > 0
    ensures result.cost == 1 && out[0] == a[0] && path[0] == 0;
example fit([9], [0] => [9], [4] => [0]) admits Fit { cost: 1 };
example fit([9], [0] => [9], [4] => [2]) forbids Fit { cost: 1 };
pub fn choose(data: &[Vec<u8>], key: usize) -> Option<usize>
    ensures key < data.len() ==> result == Some(key)
    ensures key >= data.len() ==> result == None;
example choose([[],[255,7]], 1) == Some(1);
example choose([], 1) != Some(0);
pub fn pairs(data: &[[usize;2]]) -> usize ensures result == data.len();
example pairs([[1,2],[3,4]]) == 2;
pub fn quads(data: &[[usize;4]]) -> usize ensures result == data.len();
example quads([[1,2,3,4]]) != 0;
pub fn present(data: &[u8]) -> Option<()>
    ensures data.len() == 0 ==> result == None
    ensures data.len() > 0 ==> result == Some(());
example present([]) forbids Some(());
example present([7]) admits Some(());
pub fn measure(data: &[u8]) -> Option<Fit>
    ensures match result { Some(f) => f.cost == data.len(), None => true, };
example measure([7,8]) admits Some(Fit { cost: 2 });
example measure([1]) forbids Some(Fit { cost: 0 });
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    if [ "$#" = 2 ] && [ "$tool" = "$1" ]; then
        if grep -q '^m_bool admitted=1;' "$work/code.c"; then exit 1; fi
        continue
    fi
    test "$(grep -c '^m_bool admitted=1;' "$work/code.c")" = 18
    for change in 's/\[8, 16\]/[8]/' \
        's/\[8, 16\]/[8, 16, 0]/' \
        's/\[8, 16\]/[true, 16]/' \
        's/\[8, 16\]/[8, a]/' \
        's/toggle(0) admits Some(true)/toggle(0) admits Some(3)/' \
        's/toggle(1) forbids Some(true)/toggle(1) forbids true/' \
        's/decoded(3, \[0\] => \[3\])/decoded(3, [0])/' \
        's/decoded(3, \[0\] => \[3\])/decoded(3, [0] => [3, 0])/' \
        's/decoded(3, \[0\] => \[3\])/decoded(3, [false] => [3])/' \
        's/decoded(3, \[0\] => \[3\])/decoded(3, [0] => [k])/' \
        's/forbids ();/forbids true;/' \
        's/copy(\[-7\]/copy([true]/' \
        's/copy(\[-7\]/copy([-7] => [-7]/' \
        's/\[8\] => \[-7\]/[8] => [-7, 8]/' \
        's/\[8\] => \[-7\]/[8] => [a[0]]/' \
        's/\[4\] => \[0\]/[4]/' \
        's/\[4\] => \[0\]/[4] => [true]/' \
        's/admits Fit { cost: 1 }/admits Fit { wrong: 1 }/' \
        's/admits Fit { cost: 1 }/admits Fit { cost: false }/' \
        's/255,7/256,7/' 's/255,7/true,7/' \
        's/\[\[1,2\],\[3,4\]\]/[[1,2],[3]]/' \
        's/\[\[1,2,3,4\]\]/[[1,2,3,4,5]]/' \
        's/admits Some(())/admits Some(1)/' \
        's/Some(Fit { cost: 2 })/Some(Fit { wrong: 2 })/' \
        's/Some(Fit { cost: 0 })/Some(Fit { cost: true })/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/code(8) forbids/code(8) admits/' \
        's/toggle(1) forbids/toggle(1) admits/' \
        's/decoded(3, \[0\]/decoded(2, [0]/' \
        's/decoded(3, \[2\]/decoded(9, [2]/' \
        's/copy(\[-7\]/copy([-6]/' \
        's/\[3\] => \[1\]) forbids/[3] => [-1]) forbids/' \
        's/\[4\] => \[0\]/[4] => [2]/' \
        's/admits Fit { cost: 1 }/admits Fit { cost: 2 }/' \
        's/== Some(1);/== Some(0);/' \
        's/\[\], 1) != Some(0)/[], 1) != None/' \
        's/\[3,4\]\]) == 2/[3,4]]) == 1/' \
        's/\[\[1,2,3,4\]\]) != 0/[[1,2,3,4]]) != 1/' \
        's/forbids Some(())/admits Some(())/' \
        's/Some(Fit { cost: 2 })/Some(Fit { cost: 3 })/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'word-slice-proposals-test passed with 18 proposals, 26 refusals and 14 traps.'
