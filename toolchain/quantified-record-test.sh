#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quantified-record.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Quantified optional record projections failed (%s)\n' "$1" >&2; exit 1; }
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
    let a = check::pack([7u8, 8], true);
    let b = check::pack([8u8, 9], false);
    assert match a { Some(r) => r.id == 4, None => false, };
    assert match b { Some(r) => false, None => true, };
}
#file check
pub fn pack(ip: [u8; 2], ok: bool) -> Option<Row> {
    if !ok { return None; }
    Some(Row { host: ip, id: 4 })
}
#spec check
#[derive(Copy)]
pub struct Row { pub host: [u8; 2], pub id: usize }
pub fn pack(ip: [u8; 2], ok: bool) -> Option<Row>
    ensures forall |k in 0..2| match result {
        Some(a) => a.host[k] == ip[k],
        None => !ok,
    }
    ensures forall |i in 0..2| match result {
        None => !ok,
        Some(v) => v.id > i && v.host[i] == ip[i],
    };
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/host\[k\] == ip/host[k] != ip/'
trap_bad 's/None => !ok/None => ok/'
trap_bad 's/v.id > i/v.id < i/'
trap_bad 's/host\[k\] == ip/host[2] == ip/'
for change in 's/Some(a) => a.host/Some(k) => k.host/' \
    's/a.host\[k\]/a.missing[k]/' \
    's/v.host\[i\]/a.host[i]/' \
    's/v.host\[i\]/v.host[k]/' \
    's/a.host\[k\]/a.host[false]/' \
    's/Some(v) =>/Some(_) =>/' \
    's/None => !ok/None => a.id == 4/' \
    's/a.host\[k\]/a.host[k][0]/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Quantified optional record projections passed both modes, 4 traps and 8 refusals."
