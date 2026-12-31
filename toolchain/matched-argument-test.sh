#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-matched-argument.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Match-bound fixed arguments failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() {
    let result1 = check::pack([7u8, 8], true);
    let result2 = check::pack([8u8, 9], false);
    assert match result1 { Some(r) => r.id == 4, None => false, };
    assert match result2 { Some(r) => false, None => true, };
}
#file check
pub fn pack(ip: [u8; 2], ok: bool) -> Option<Row> {
    if !ok { return None; }
    Some(Row { ip: ip, tags: [4u64; 2], id: 4 })
}
#spec check
#[derive(Copy)]
pub struct Row { pub ip: [u8; 2], pub tags: [u64; 2], pub id: usize }
spec fn address(data: [u8; 2]) -> bool { data[0] == 7 && data[1] == 8 }
spec fn levels(data: [u64; 2]) -> bool { data[0] == 4 && data[1] == 4 }
pub fn pack(ip: [u8; 2], ok: bool) -> Option<Row>
    ensures match result {
        Some(a) => a.id == 4 && address(a.ip) && levels(a.tags),
        None => !ok,
    };
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/data\[0\] == 7/data[0] == 6/'
trap_bad 's/data\[0\] == 4/data[0] == 5/'
trap_bad 's/None => !ok/None => ok/'
for change in 's/address(a.ip)/address(a.tags)/' \
    's/levels(a.tags)/levels(a.ip)/' \
    's/address(a.ip)/address(missing.ip)/' \
    's/address(a.ip)/address(a.missing)/' \
    's/address(a.ip)/address(a.ip[0])/' \
    's/address(a.ip)/address(a.id)/' \
    's/None => !ok/None => address(a.ip)/' \
    's/address(data: \[u8; 2\])/address(data: [u8; 3])/' \
    's/levels(data: \[u64; 2\])/levels(data: [u64; 3])/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Match-bound fixed arguments passed both modes, 3 traps and 9 refusals."
