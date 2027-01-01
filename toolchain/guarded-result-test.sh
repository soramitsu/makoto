#!/bin/sh
# A short-circuited predicate may inspect an optional scalar in the
# result. The selected arm alone supplies the capture and evaluates it.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guarded-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/valid" <<'MKT'
mod count;
use count::length;
fn main() -> u8 {
    let widths: [usize;2] = [7,3];
    if length(&widths) != Some(7) { return 1; }
    if length(&widths[0..0]) != Some(1) { return 2; }
    if length(&widths[1..2]) != None { return 3; }
    0
}
#file count
pub fn length(widths: &[usize]) -> Option<usize> {
    if widths.len() == 0 { return Some(1); }
    if widths.len() == 1 { return None; }
    Some(widths[0])
}
#spec count
pub fn length(widths: &[usize]) -> Option<usize>
    ensures widths.len() != 0 || match result { Some(value) => value == 1, None => false, }
    ensures widths.len() != 1 || match result { None => true, Some(_) => false, }
    ensures widths.len() < 2 || match result { None => false, Some(n) => n == widths[0], };
example length([]) admits Some(1);
example length([]) forbids Some(0);
example length([1]) admits None;
example length([usize::MAX,2]) admits Some(usize::MAX);
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$2" "$tmp/code.c" -o "$tmp/run"
}
for tool in "$seed" "$checked"; do
    build "$tmp/valid" -UMAKOTO_TEST
    "$tmp/run"
done
build "$tmp/valid" -DMAKOTO_TEST
"$tmp/run"
reject() {
    sed "$1" "$tmp/valid" > "$tmp/bad"
    if cmp -s "$tmp/valid" "$tmp/bad" || "$checked" < "$tmp/bad" > "$tmp/code.c" 2> "$tmp/err"; then
        echo "Invalid guarded result admitted for $1" >&2
        exit 1
    fi
}
reject 's/Some(value) => value/Some(value) => missing/'
reject 's/value == 1, None => false/value == 1, None => value == 0/'
reject 's/Some(value) => value/Some(widths) => widths/'
reject 's/value == 1, None => false/value == 1, Some(_) => false/'
reject 's/Some(value) => value == 1/None => true/'
reject 's/widths.len() != 1 ||/value == 1 ||/'
reject 's/Some(usize::MAX)/Some(u8::MAX)/'
for edit in 's/return Some(1);/return Some(2);/' 's/return None;/return Some(0);/' 's/Some(widths\[0\])/Some(widths[1])/' 's/forbids Some(0)/admits Some(0)/'; do
    sed "$edit" "$tmp/valid" > "$tmp/bad"
    mode=-UMAKOTO_TEST
    case "$edit" in *forbids*) mode=-DMAKOTO_TEST;; esac
    build "$tmp/bad" "$mode"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    if test "$rc" != 101;then echo "Missing postcondition trap for $edit" >&2;exit 1;fi
done
echo 'Optional results passed guarded captures, seven rejections and four traps.'
