#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-enum.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional enum check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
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
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod samples;
fn main() {}
#file samples
pub fn grade(x: u16) -> Option<Grade> {
    if x == 0 { return None; }
    if x < 5 { return Some(Grade::Low); }
    Some(Grade::High)
}
pub fn mark(x: u8) -> Option<Mark> {
    if x == 0 { return Some(Mark::Empty); }
    Some(Mark::Code(x))
}
#spec samples
pub enum Grade { Low, High }
#[derive(Copy)] pub enum Mark { Empty, Code(u8) }
#[derive(Copy)] pub enum Wrong { Low, High, Code(u8) }
pub fn grade(x: u16) -> Option<Grade>
    ensures result == (if x == 0 { None } else if x < 5 { Some(Grade::Low) } else { Some(Grade::High) });
example grade(4) == Some(Grade::Low);
example grade(5) != Some(Grade::Low);
example grade(0) == None;
example grade(1) != None;
pub fn mark(x: u8) -> Option<Mark>
    ensures result == (if x == 0 { Some(Mark::Empty) } else { Some(Mark::Code(x)) });
example mark(0) == Some(Mark::Empty);
example mark(3) == Some(Mark::Code(3u8));
example mark(3) != Some(Mark::Code(2));
example mark(1) != None;
MKT
build "$seed" "$work/main.mkt"
"$work/test"
build "$checked" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 8 ] || fail 'proposal count'
"$work/test"
trap_bad 's/grade(4) ==/grade(4) !=/'
trap_bad 's/grade(0) ==/grade(0) !=/'
trap_bad 's/mark(3) ==/mark(3) !=/'
trap_bad 's/Code(2)/Code(3)/'
reject 's/== Some(Grade::Low);/== Some(Wrong::Low);/'
reject 's/== Some(Grade::Low);/== Some(Grade::Missing);/'
reject 's/== Some(Grade::Low);/== Some(Grade::Low(1));/'
reject 's/== Some(Grade::Low);/== Some(Grade::Low, Grade::High);/'
reject 's/== Some(Grade::Low);/== Some(0);/'
reject 's/== Some(Grade::Low);/== Some();/'
reject 's/== Some(Grade::Low);/== Grade::Low;/'
reject 's/== None;/== None();/'
reject 's/== None;/== None == None;/'
reject 's/Code(3u8)/Code(3u16)/'
reject 's/Code(3u8)/Code(256)/'
reject 's/Code(3u8)/Code(x)/'
reject 's/Code(3u8)/Code(1 + 2)/'
reject 's/Code(3u8)/Code(3, 4)/'
reject 's/Code(3u8)/Code()/'
reject 's/Code(3u8)/Code/'
reject 's/Mark::Code(3u8)/Wrong::Code(3u8)/'
reject 's/Mark::Code(3u8)/Some(Mark::Code(3u8))/'
echo 'Optional enums passed eight checked proposals, four traps and 18 refusals.'
