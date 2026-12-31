#!/bin/sh
# Test host.mkt against what the shell and POSIX utilities report.
# usage: check.sh [COMPILER]   (default target/selfhost/makoto-seed)
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/selfhost/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/host-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
std="bytes little_endian path fs directory file_args decimal"
OPTIMIZE=-O1 sh selfhost/build-tool.sh "$compiler" selfhost/host/host_test.mkt "$tmp/test" --std "$std" --host &
plain=$!
SANITIZE=1 OPTIMIZE=-O1 sh selfhost/build-tool.sh "$compiler" selfhost/host/host_test.mkt "$tmp/checked" \
    --std "$std" --host
wait "$plain"

# POSIX fixes SIGTERM at 15, so a program it ends reports 271.
run() {
    mkdir "$tmp/$1.work"
    work=$(CDPATH='' cd "$tmp/$1.work" && pwd -P)
    cat > "$tmp/$1.want" <<END
3 [out] [err]
0 [fed
|0|/bin/sh] []
0 [$work
A=1
B=x=y
] []
0 [HOST_KEEP=k
HOST_NEW=n
] []
271 [] []
-60000 [partial] []
-27 [] []
-2 [] []
-13 [] []
0 [<one><two><><a b=c>] []
-22 [] []
-2 [] []
$(LC_ALL=C cat "$work/none" 2>&1 | sed 's/.*: //') (os error 2)
$(LC_ALL=C cat "$work" 2>&1 | sed 's/.*: //') (os error 21)

0
0
0
-17
-17
0
0
-22
493
0
0
384
0
-17
0
0
0
0
-40
0
-2
-22
-22
-22
0
0
-2
END
    (umask 022; HOST_KEEP=k HOST_DROP=1 HOST_DROPPED=2 "$tmp/$1" "$work" > "$tmp/$1.got")
    diff "$tmp/$1.want" "$tmp/$1.got"
}
run test & plain=$!
run checked
wait "$plain"

# A program without exactly one of each call is refused.
printf 'int main(void) { return 0; }\n' > "$tmp/none.c"
if sh selfhost/host/bind.sh "$tmp/none.c" "$tmp/bound.c" 2> "$tmp/err"; then
    echo "check.sh: bound a program without host calls" >&2; exit 1; fi
grep -q 'expected one host call named sys_spawn, found 0' "$tmp/err"
echo "Host calls: 12 programs, 25 file operations, an exclusive lock and an unbound program refused"
