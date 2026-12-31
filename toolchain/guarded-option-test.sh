#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guarded-option.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional record fields in guarded postconditions failed (%s)\n' "$1" >&2; exit 1; }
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
    let r = check::Entry { n: 7, tag: true };
    let yes = check::ok(Some(r));
    let no = check::ok(None);
    assert yes && !no;
}
#file check
pub fn ok(arg: Option<Entry>) -> bool {
    match arg { Some(v) => v.tag && v.n == 7, None => false, }
}
#spec check
#[derive(Copy)]
pub struct Entry { pub n: usize, pub tag: bool }
pub fn ok(arg: Option<Entry>) -> bool
    ensures result ==> match arg { None => false, Some(x) => x.tag && x.n == 7, }
    ensures !result ==> match arg { Some(y) => !y.tag || y.n != 7, None => true, };
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/x.n == 7/x.n == 8/'
trap_bad 's/None => true/None => false/'
trap_bad 's/x.tag \&\&/!x.tag \&\&/'
for change in 's/None => false, Some(x)/None => x.tag, Some(x)/' \
    's/x.tag \&\&/x.bad \&\&/' \
    's/y.n != 7/x.n != 7/' \
    's/y.n != 7/y.n != false/' \
    's/Some(x)/Some(_)/' \
    's/Some(x) => x.tag \&\& x.n/Some(arg) => arg.tag \&\& arg.n/' \
    's/match arg { None/match result { None/' \
    's/x.n == 7/x.n == 7 \&\& x.n/' \
    's/None => false, Some(x)/Some(q) => false, Some(x)/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Optional record fields in guarded postconditions passed both modes, 3 traps and 9 refusals."
