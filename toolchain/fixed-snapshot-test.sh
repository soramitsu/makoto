#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-snapshot.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'fixed-snapshot check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() { let ok: bool = check::sample([7u8, 8, 9]); assert ok; }
#file check
pub fn sample(a: [u8; 3]) -> bool {
    let mut data: [u8; 3] = a;
    ghost let before = data;
    data[0] = 0;
    proof {
        inspect(before, data, Some(a));
        inspect(before, data, None);
    }
    true
}
#spec check
spec fn first(data: Seq<u8>) -> bool { data.len() == 3 && data[0] == 7 }
pub fn sample(a: [u8; 3]) -> bool requires a[0] == 7 ensures result;
#proof check
lemma inspect(prior: [u8; 3], now: [u8; 3], arg: Option<[u8; 3]>)
    requires match arg { Some(v) => first(v), None => true, }
    requires prior[0] == 7 && now[0] == 0
    ensures prior[0] != now[0]
{
    assert prior[0] != now[0];
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/prior\[0\] == 7/prior[0] == 6/'
trap_bad 's/now\[0\] == 0/now[0] == 8/'
trap_bad 's/data\[0\] == 7/data[0] == 6/'
for change in 's/prior: \[u8; 3\]/prior: [u8; 4]/' \
    's/before = data;/before = data@;/' \
    's/Some(v) => first(v)/Some(v) => first(unknown)/' \
    's/None => true/None => first(v)/' \
    's/Some(v) => first(v)/Some(v) => first(\&v)/' \
    's/first(v)/first(v, v)/' \
    's/first(v)/first(v[0])/' \
    's/let before = data;/let before = data[0];/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Fixed snapshots passed both modes, 3 traps and 8 refusals."
