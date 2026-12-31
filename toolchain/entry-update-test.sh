#!/bin/sh
# A postcondition compares every row, including untouched rows, with the snapshot.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-entry-update.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Band;
use rows::Visit;
fn put(tab: &mut [Band], s: usize, w: Band)
    requires s < tab.len()
    ensures tab.len() == old(tab).len() && tab == old(tab).update(s, w) && tab[s] == w
{
    tab[s] = w;
}
fn set(v: &mut [Visit], w: Visit)
    requires v.len() >= 2 && v[1] != w
    ensures v == old(v).update(1, w)
    ensures v != old(v).update(0, w)
{
    v[1] = w;
}
fn main() {
    let a = Band { low: 4, high: 7 };
    let b = Band { low: 4, high: 8 };
    let mut bands = [Band { low: 4, high: 7 }; 3];
    put(&mut bands, 1, b);
    assert bands[1] == b;
    let after = Visit { state: 1, saved: b };
    let mut visits = [Visit { state: 1, saved: a }; 2];
    set(&mut visits, after);
    assert visits[1] == after;
}
#file rows
#spec rows
#[derive(Copy)]
pub struct Band { pub low: i64, pub high: i64 }
#[derive(Copy)]
pub struct Visit { pub state: usize, pub saved: Band }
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
pair=$#
index=0
checked=0
for tool do
    index=$((index + 1))
    build "$work/input"
    "$work/app"
    if [ "${CHECKED:-0}" != 1 ] && { [ "$pair" != 2 ] || [ "$index" != 2 ]; }; then continue; fi
    checked=1
    for change in 's/tab == old(tab)/tab < old(tab)/' \
        's/tab == old(tab)/tab == old(w)/' \
        's/tab == old(tab)/tab == old(missing)/' \
        's/tab == old(tab)/tab == old(tab[0])/' \
        's/tab == old(tab)/tab == tab/' \
        's/\.update(s, w)/.update(false, w)/' \
        's/\.update(s, w)/.update(s, s)/' \
        's/\.update(s, w)/.update(s, w.high)/' \
        's/\.update(s, w)/.update(s, w, w)/' \
        's/\.update(s, w)/.update(s)/' \
        's/\.update(s, w)/.update(s, missing)/' \
        's/\.update(s, w)/.update(s, w).len()/' \
        's/\.update(s, w)/.update(s, w)[s]/' \
        's/\.update(s, w)/.update(s, w).update(s, w)/' \
        's/ensures tab.len()/requires tab.len()/' \
        's/tab\[s\] = w;/assert tab == old(tab).update(s, w); tab[s] = w;/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/tab == old(tab)/tab != old(tab)/' \
        's/\.update(s, w)/.update(0, w)/' \
        's/\.update(s, w)/.update(tab.len(), w)/' \
        's/\.update(s, w)/.update(usize::MAX, w)/' \
        's/tab\[s\] = w;/tab[0] = w; tab[s] = w;/' \
        's/tab\[s\] = w;/tab[2] = w; tab[s] = w;/' \
        's/v\[1\] = w;/v[0] = w; v[1] = w;/' \
        's/v != old(v)/v == old(v)/'; do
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
if [ "$checked" = 1 ]; then
    echo 'Checked entry-update-test passed with 16 refusals and 8 traps.'
else
    echo 'Ordinary entry-update-test passed.'
fi
