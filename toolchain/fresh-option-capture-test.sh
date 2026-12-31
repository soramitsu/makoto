#!/bin/sh
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fresh-record.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Fresh optional scalar record failed (%s)\n' "$1" >&2; exit 1; }
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad";then fail "missing $1";fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    [ "$rc" = 1 ] && grep -q 'unsupported or invalid' "$tmp/err" || fail "$1"
}
cat > "$tmp/source" <<'MKT'
struct Span { start: usize, end: usize }
struct Other { start: usize, end: usize }
fn word(n: usize) -> Option<Span> {
    if n == 0 { return None; }
    Some(Span { start: 0, end: n })
}
fn fold(n: usize) -> usize {
    let mut i = n;
    let mut seen = 0usize;
    while i <= n
        invariant i <= n
        decreases i
    {
        let span = match word(i) {
            Some(s) => s,
            None => { return seen; },
        };
        if span.start > span.end { return 99; }
        seen += span.end;
        if i == 0 { return 99; }
        i -= 1;
    }
    99
}
fn main() {
    assert fold(0) == 0;
    assert fold(1) == 1;
    assert fold(5) == 15;
}
MKT
for tool in "$1" "$2";do
    "$tool" < "$tmp/source" > "$tmp/out.c"
    grep -q ' = take_record_[0-9]*(&v_s);' "$tmp/out.c" || fail 'move'
    cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/out.c" -o "$tmp/out"
    "$tmp/out"
    reject 's/let span = match word(i)/let pending = word(i); let span = match pending/'
    reject 's/let span = match/let span: Other = match/'
    reject 's/Some(s) => s/Some(s) => i/'
    reject 's/Some(s) => s/Some(s) => missing/'
    reject 's/Some(s) => s/Some(_) => s/'
    reject 's/Some(s) => s/Some(s) => s.end/'
    reject 's/Some(s) => s/Some(s) => \&s/'
    reject 's/Some(s) => s/Some(s) => s, Some(t) => t/'
    reject 's/None => { return seen; }/None => Span { start: 0, end: 1 }/'
    reject 's/Some(s) => s/Some(s) => s, None => s/'
    reject 's/let span = match/let spare = Span { start: 0, end: 1 }; let span = match/;s/Some(s) => s/Some(s) => spare/'
done
echo 'Fresh scalar records moved through loop matches, with eleven refusal controls.'
