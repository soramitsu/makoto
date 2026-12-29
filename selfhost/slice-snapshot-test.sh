#!/bin/sh
# Preserve the rows at each ghost binding through writes and early exits.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slice-snapshot.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Band;
fn main() {
    let mut bands = [Band { lo: 1, hi: 8 }; 3];
    rows::fill(&mut bands, 2);
    assert bands[0].lo == 4 && bands[1].lo == 4 && bands[2].lo == 1;
    rows::view(&bands[0..0]);
    rows::view(&bands);
}
#file rows
pub fn fill(tab: &mut [Band], n: usize)
    requires n <= tab.len()
{
    let mut j = 0usize;
    while j < n
        invariant j <= n && n <= tab.len()
        decreases n - j
    {
        ghost let before = tab@;
        let w = Band { lo: 4, hi: 6 };
        tab[j] = w;
        proof {
            extended(before, tab, j as int, w);
            narrow(before[j], w);
            assert before[j].lo == 1;
        }
        if j == 1 { return; }
        j = j + 1;
    }
}
pub fn view(tab: &[Band]) {
    ghost let prior = tab@;
    proof { agree(prior, tab); }
}
#spec rows
#[derive(Copy)]
pub struct Band { pub lo: i64, pub hi: i64 }
#[derive(Copy)]
pub struct Other { pub lo: i64, pub hi: i64 }
#proof rows
lemma extended(x: Seq<Band>, y: Seq<Band>, s: int, w: Band)
    requires x.len() == y.len() && 0 <= s && s < x.len() && y == x.update(s, w)
    ensures y[s] == w
{}
lemma narrow(x: Band, w: Band)
    requires x.lo < w.lo && w.hi < x.hi
    ensures x.lo <= w.lo
{}
lemma agree(x: Seq<Band>, y: Seq<Band>)
    requires x.len() == y.len()
    ensures x.len() == y.len()
{}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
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
    for change in 's/ghost let before/let before/' \
        's/ghost let before/ghost let tab/' \
        's/before = tab@/before = tab/' \
        's/before = tab@/before = tab@@/' \
        's/before = tab@/before = missing@/' \
        's/before = tab@/before = tab[0]@/' \
        's/before = tab@/before = tab@.update(j, w)/' \
        's/extended(before,/extended(before@,/' \
        's/extended(before,/extended(old(before),/' \
        's/extended(before,/extended(missing,/' \
        's/agree(x: Seq<Band>/agree(x: Seq<Other>/' \
        's/narrow(x: Band/narrow(x: Other/' \
        's/narrow(before\[j\],/narrow(before[true],/' \
        's/narrow(before\[j\],/narrow(before[missing],/' \
        's/assert before\[j\].lo/assert before[j].missing/' \
        's/tab\[j\] = w;/tab[j] = before[j];/' \
        's/tab\[j\] = w;/before[j] = w;/' \
        's/tab\[j\] = w;/let hidden = before; tab[j] = w;/' \
        's/tab\[j\] = w;/let hidden = before[j].lo; tab[j] = w;/' \
        's/tab\[j\] = w;/let hidden = before.len(); tab[j] = w;/' \
        's/j = j + 1;/j = before.len();/' \
        's/proof { agree(prior, tab); }/proof { agree(before, tab); }/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/narrow(before\[j\],/narrow(before[3],/' \
        's/narrow(before\[j\],/narrow(before[-1],/' \
        's/assert before\[j\].lo == 1/assert before[j].lo == 4/' \
        's/assert before\[j\].lo/assert before[3].lo/' \
        's/tab\[j\] = w;/tab[j] = w; tab[2] = w;/' \
        's/extended(before, tab/extended(tab, before/' \
        's/ensures x.len() == y.len()/ensures x.len() != y.len()/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'slice-snapshot-test passed with 22 refusals and seven traps.'
