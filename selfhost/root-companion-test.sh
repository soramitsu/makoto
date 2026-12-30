#!/bin/sh
# A root invariant can call its companion model without importing sibling models.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-root-companion.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
pub fn count(values: &[i64], needle: i64) -> usize {
    let mut n = 0usize;
    let mut c = 0usize;
    while n < values.len()
        invariant n <= values.len() && c <= n && c == hits(values, needle, n as int)
        decreases values.len() - n
    {
        if values[n] == needle { c = c + 1; }
        n = n + 1;
    }
    c
}
fn main() {
    let a: [i64; 4] = [-3, 0, 7, -3];
    let n = count(&a, -3);
    assert n == 2;
    assert rows::check(4);
}
#file rows
pub fn check(x: usize) -> bool {
    assert hits(x as int) == 5;
    true
}
#spec main
pub spec fn hits(values: Seq<i64>, needle: i64, n: int) -> int
    decreases n
{
    if n <= 0 { 0 }
    else if n > values.len() { 0 }
    else { hits(values, needle, n - 1) + (if values[n - 1] == needle { 1 } else { 0 }) }
}
pub fn count(values: &[i64], needle: i64) -> usize
    ensures result == hits(values, needle, values.len());
#spec rows
spec fn hits(x: int) -> int { x + 1 }
pub fn check(x: usize) -> bool ensures result;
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
    for change in 's/c == hits(values/c == missing(values/' \
        's/c == hits(values, needle, n as int)/c == hits(values, needle)/' \
        's/c == hits(values, needle, n as int)/c == hits(values, needle, n as int, 0)/' \
        's/c == hits(values, needle/c == hits(values, true/' \
        's/c == hits(values, needle/c == hits(needle, values/' \
        's/c == hits(values, needle, n as int)/c == hits(values, needle, false)/' \
        's/c == hits(values, needle, n as int)/c == hits(n as int)/' \
        's/c == hits(values, needle, n as int)/c == elsewhere(n as int)/;s/hits(x/elsewhere(x/g' \
        's/c == hits(values/c == main::hits(values/' \
        's/^    c$/    hits(values, needle, n as int)/' \
        's/assert hits(x as int) == 5;/assert hits(x as int, 0, 0) == 5;/' \
        's/#spec main/#spec wrong/' \
        's/#spec main/#spec rows/' \
        's/#spec main/#proof main/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" = 1 ] && [ "$change" = 's/#spec main/#spec wrong/' ]; then
            grep -q '^makoto-seed: cyclic, invalid or oversized module graph' "$work/log"
        elif [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/c == hits(values/c != hits(values/' \
        's/c == hits(values, needle/c == hits(values, 7/' \
        's/values\[n - 1\] == needle/values[n - 1] != needle/' \
        's/c = c + 1/c = c + 0/' \
        's/{ x + 1 }/{ x + 2 }/'; do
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
echo 'root-companion-test passed with 14 refusals and five traps.'
