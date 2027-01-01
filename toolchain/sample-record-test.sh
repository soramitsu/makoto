#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sample-record.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Example record check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod table;
fn main() {
    let outcome = table::read(b"x", 1);
    assert outcome.ok;
}
#file table
pub fn read(a: &[u8], depth: usize) -> Report {
    if depth > 0 { return read(&a, depth - 1); }
    Report { ok: a.len() != 0, mark: 0 }
}
#spec table
pub struct Report { pub ok: bool, pub mark: usize }
pub fn read(a: &[u8], depth: usize) -> Report
    ensures result.mark == 0 && (result.ok <==> a.len() != 0)
    decreases depth;
example read(b"x", 2) == Report { ok: true, mark: 0 };
example read(b"", 1) != Report { ok: false, mark: 1 };
MKT
build "$seed" "$work/main.mkt"
"$work/test"
build "$checked" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=' "$work/test.c")" = 2 ]
"$work/test"
for change in 's/ok: true, mark: 0/ok: false, mark: 0/' 's/ok: false, mark: 1/ok: false, mark: 0/'; do
    mutate "$change"
    build "$checked" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "$change"
    grep -q 'Makoto runtime check failed' "$work/log"
done
reject 's/ok: true, mark: 0/ok: 1, mark: 0/'
reject 's/ok: true, mark: 0/ok: true, mark: depth/'
reject 's/ok: true, mark: 0/ok: true, mark: false/'
reject 's/ok: true, mark: 0/ok: true, mark: 0, mark: 1/'
reject 's/ok: true, mark: 0/ok: true/'
reject 's/ok: true, mark: 0/ok: true, missing: 0/'
reject 's/ok: true, mark: 0/ok: true, mark: 18446744073709551616usize/'
reject 's/decreases depth;/decreases a;/'
reject 's/decreases depth;/decreases absent;/'
printf 'Record example proposals, decreasing calls, two traps and nine refusals passed.\n'
