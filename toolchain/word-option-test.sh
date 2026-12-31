#!/bin/sh
# Check closed optional unsigned proposals on both word-slice widths.
# A result differing in the high half must fail the u128 postcondition.
set -eu
checked=${2:-${1:?expected checked compiler}}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Word-slice proposal failed (%s)\n' "$1" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
mod wide;
fn main() {}
#file wide
pub fn read(xs: &[u64], i: usize) -> Option<u128> {
    if i >= xs.len() { return None; }
    Some(u128::MAX)
}
pub fn count(xs: &[u32]) -> Option<usize> {
    Some(xs.len())
}
#spec wide
pub fn read(xs: &[u64], i: usize) -> Option<u128>
    ensures match result { Some(v) => i < xs.len() && v == u128::MAX, None => i >= xs.len(), };
example read([u64::MAX], 0) admits Some(u128::MAX);
example read([1u64; 3], 2) admits Some(340282366920938463463374607431768211455u128);
example read([7], 0) forbids Some(18446744073709551615u128);
example read([], 0) admits None;
example read([8], 0) forbids None;
example read([0], usize::MAX) forbids Some(0);
pub fn count(xs: &[u32]) -> Option<usize>
    ensures match result { Some(v) => v == xs.len(), None => false, };
example count([u32::MAX]) admits Some(1);
example count([]) forbids Some(1);
MKT
compile() {
    "$checked" < "$1" > "$tmp/example.c" || fail "$1"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/example.c")" = 8 ] || fail 'proposal count'
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/example.c" -o "$tmp/test"
}
change() {
    sed "$1" "$tmp/input" > "$tmp/mutant"
    if cmp -s "$tmp/input" "$tmp/mutant"; then fail "$1 absent"; fi
}
reject() {
    change "$1"
    rc=0
    "$checked" < "$tmp/mutant" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] && grep -Fq "${2:-unsupported or invalid}" "$tmp/error" || fail "$1"
}
trap_bad() {
    change "$1"
    compile "$tmp/mutant"
    rc=0
    "$tmp/test" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail "$1"
}
compile "$tmp/input"
"$tmp/test"
reject 's/read(\[u64::MAX\]/read([u32::MAX]/'
reject 's/read(\[1u64/read([1u128/'
reject 's/admits Some(u128::MAX)/admits Some(u64::MAX)/'
reject 's/admits Some(u128::MAX)/admits Some(i)/'
reject 's/admits Some(u128::MAX)/admits Some(true)/'
reject 's/admits Some(u128::MAX)/admits Some(1, 2)/'
reject 's/768211455u128/768211456u128/' 'invalid token, comment or string'
reject 's/admits None/admits None(0)/'
trap_bad 's/forbids Some(184467/admits Some(184467/'
trap_bad 's/admits Some(u128::MAX)/forbids Some(u128::MAX)/'
trap_bad 's/admits None/forbids None/'
trap_bad 's/forbids None/admits None/'
echo 'Word-slice optional results passed 8 proposals, 8 refusals and 4 traps.'
