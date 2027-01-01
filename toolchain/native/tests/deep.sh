#!/bin/sh
# Check that running out of stack stops at the guard page, with a signal
# and no other effect, and that ordinary recursion is deep enough.
#   sh deep.sh TOOLS
# ../linux/check.sh sets LINK and RUN, as for classes.sh.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-deep.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
bad=0
build() {
    "$tools/flow" > "$work/flow"
    "$tools/arm64" < "$work/flow" > "$work/program.o"
    ${LINK:-cc -o} "$work/program" "$work/program.o" "$tools/runtime.o"
}
# stops NAME: a source on standard input that recurses without end.
stops() {
    build
    status=0
    (ulimit -c 0; ${RUN:-} "$work/program" > "$work/out" 2> "$work/error") 2> /dev/null || status=$?
    # SIGSEGV or SIGBUS, as the seed's C.
    if [ "$status" -ne 139 ] && [ "$status" -ne 138 ] || [ -s "$work/error" ] || [ -s "$work/out" ]; then
        echo "$1: status $status, $(head -c 200 "$work/error") $(head -c 100 "$work/out")"; bad=1
    fi
}
stops small <<'SOURCE'
fn f(n: u64) -> u64 { if n == 0 { return 0; } return f(n +% 1) +% 1; }
fn main() uses io { print_uint(f(1)); }
SOURCE
# A frame of many pages must not step over the guard page.
stops large <<'SOURCE'
fn f(n: u64) -> u64 {
    let mut a: [u64; 60000] = [0; 60000];
    if n == 0 { return a[7]; }
    a[59999] = 3;
    return f(n +% 1) +% a[59999];
}
fn main() uses io { print_uint(f(1)); }
SOURCE
stops arguments <<'SOURCE'
fn f(a: u64, b: u64, c: u64, d: u64, e: u64, f0: u64, g: u64, h: u64, i: u64, j: u64) -> u64 {
    if a == 0 { return j; }
    return f(a +% 1, b, c, d, e, f0, g, h, i, j) +% i;
}
fn main() uses io { print_uint(f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)); }
SOURCE
build <<'SOURCE'
fn f(n: u64) -> u64 { if n == 0 { return 0; } return f(n - 1) + 1; }
fn main() uses io { print_uint(f(1000000)); }
SOURCE
[ "$(${RUN:-} "$work/program")" = 1000000 ] || { echo 'recursion to a depth of 1000000 fails'; bad=1; }
[ "$bad" -eq 0 ] || exit 1
echo '3 programs stop at the guard page, and one recurses a million times'
