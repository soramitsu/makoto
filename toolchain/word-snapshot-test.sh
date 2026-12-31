#!/bin/sh
# Compare entry snapshots at their declared width, including an empty
# range and changes confined to the high byte of the last element.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-width.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn mutate(a: &mut [u32], b: &mut [u16], change: bool)
    requires a.len() == 2 && b.len() == 2
    requires a[1] == 7 && b[1] == 4
    ensures !change ==> a[1] == 7 && b[1] == 4
    ensures change ==> a[1] == 2147483655 && b[1] == 32772
    ensures !change ==> a@ == old(a)@ && b@ == old(b)@
    ensures change ==> a@ != old(a)@ && b@ != old(b)@
{
    if change {
        a[1] = 2147483655u32;
        b[1] = 32772u16;
    }
}
fn empty(a: &mut [u32], b: &mut [u16])
    ensures a@ == old(a)@ && b@ == old(b)@
{}
fn main() {
    let mut words: [u32;2] = [11, 7];
    let mut halves: [u16;2] = [3, 4];
    mutate(&mut words, &mut halves, false);
    mutate(&mut words, &mut halves, true);
    assert words[1] == 2147483655 && halves[1] == 32772;
    empty(&mut words[2..2], &mut halves[2..2]);
}
MKT
build() {
    "$compiler" < "$1" > "$work/output.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/output.c" -o "$work/bin"
}
edit() {
    sed "$1" "$work/input" > "$work/edit"
    if cmp -s "$work/input" "$work/edit"; then echo "Missing edit $1" >&2; exit 1; fi
}
for compiler do
    build "$work/input"
    "$work/bin"
    for change in 's/a@ != old(a)@/a@ != old(b)@/' 's/b@ != old(b)@/b@ != old(b)/' \
        's/a@ != old(a)@/a@ != old(a)@ @/' 's/a.len() == 2/a@ == old(a)@/'; do
        edit "$change"
        rc=0
        "$compiler" < "$work/edit" > "$work/output.c" 2> "$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error' "$work/output.c"; then
            echo "Expected compiler refusal for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/a@ != old(a)@/a@ == old(a)@/' 's/b@ != old(b)@/b@ == old(b)@/' \
        's/!change ==> a@ ==/!change ==> a@ !=/' 's/== old(a)@ \&\& b@ ==/== old(a)@ \&\& b@ !=/'; do
        edit "$change"
        build "$work/edit"
        rc=0
        "$work/bin" > "$work/out" 2> "$work/log" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected runtime failure for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Word snapshots passed with four refusals and four traps.'
