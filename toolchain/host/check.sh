#!/bin/sh
# Test host.mkt against what the shell and POSIX utilities report.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
# Windows has other answers, which windows/check.sh expects. The last step
# runs it, and on Windows it is the only one.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) exec sh "$root/toolchain/host/windows/check.sh" "$@" ;; esac
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/host-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
std="bytes little_endian path fs directory file_args decimal"
# Every byte value, and a length that no buffer size divides.
awk 'BEGIN { for (i = 0; i < 1021; i++) printf "%c", i % 128 }' > "$tmp/data"
printf '\200\377\000\n"\\' >> "$tmp/data"
OPTIMIZE=-O1 sh toolchain/build-tool.sh "$compiler" toolchain/host/host_test.mkt "$tmp/test" --std "$std" --embed "$tmp/data" &
plain=$!
SANITIZE=1 OPTIMIZE=-O1 sh toolchain/build-tool.sh "$compiler" toolchain/host/host_test.mkt "$tmp/checked" \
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
-20
0
-17
0
-13
0
-2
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
0
0
0
-2
0
0
0
0
0
0
0
-22
0
-22
-2
-22
-22
0
0
-27
0
-2
-22
0
0
-9
0
-17
-22
448
0
0
0
0
0
-17
0
-2
-2
-22
-22
-20
0
0
0
0
0
0
0
0
0
0
0
-9
-9
0
END
    (umask 022; HOST_KEEP=k HOST_DROP=1 HOST_DROPPED=2 "$tmp/$1" "$work" > "$tmp/$1.got")
    diff "$tmp/$1.want" "$tmp/$1.got"
    status=0
    last=$("$tmp/$1" "$work" exit) || status=$?
    [ "$status" = 7 ] && [ "$last" = "last words" ]
    # ENOBUFS has no one number.
    HOST_KEEP='a b' HOST_EMPTY='' HOST_LONG=ab "$tmp/$1" "$work" variables > "$tmp/$1.set"
    case "$(cat "$tmp/$1.set")" in '<a b><>--55'|'<a b><>--105') ;; *) echo "check.sh: environment" >&2; exit 1 ;; esac
}
# The first program holds a file and the second was built without one.
contents() {
    "$tmp/test" "$tmp" embedded > "$tmp/copy"
    { cat "$tmp/data"; echo 0; } | cmp - "$tmp/copy"
    [ "$("$tmp/checked" "$tmp" embedded)" = -2 ]
}
# A program knows its own path through a link, and refuses a buffer that is
# too small for it.
itself() {
    real=$(CDPATH='' cd "$tmp" && pwd -P)
    ln -s "$tmp/$1" "$tmp/$1.link"
    for name in "$tmp/$1" "$tmp/$1.link"; do
        "$name" "$tmp" program > "$tmp/$1.path"
        case "$(cat "$tmp/$1.path")" in "$real/$1
-55"|"$real/$1
-105") ;; *) echo "check.sh: program path" >&2; exit 1 ;; esac
    done
}
# The output of a program can go to the standard error.
moved() {
    "$tmp/$1" "$tmp" errors > "$tmp/$1.out" 2> "$tmp/$1.err"
    printf '3\nout3\n' | cmp - "$tmp/$1.out"
    printf 'outerrerr' | cmp - "$tmp/$1.err"
}
# A signal to a program alone ends the programs below it too. A script says
# which these are: itself, the program that started it, and the first one.
gone() { for pid do ! kill -0 "$pid" 2> /dev/null || return 1; done; }
await() { # TENTHS OF A SECOND, COMMAND ...
    left=$1; shift
    while ! "$@"; do left=$((left - 1)); [ "$left" -gt 0 ] || return 1; sleep 0.1; done
}
# shellcheck disable=SC2016
ready='echo "$$ $PPID $HOST_FIRST" > "$HOST_READY.new" && mv "$HOST_READY.new" "$HOST_READY"'
ended() { # PROGRAM SIGNAL NUMBER child|grandchild SCRIPT
    rm -f "$tmp/ready"
    { if await 600 test -s "$tmp/ready"; then read -r _ _ pid < "$tmp/ready"; kill -"$2" "$pid"; fi; } & killer=$!
    status=0
    # shellcheck disable=SC2016
    { HOST_READY=$tmp/ready sh -c 'export HOST_FIRST=$$; exec "$@"' sh "$tmp/$1" "$tmp" "$4" "$5" > "$tmp/ended" 2>&1 || status=$?; } 2> /dev/null
    wait "$killer"
    [ -s "$tmp/ready" ] || { echo "check.sh: the script below $1 did not run to its end: $(cat "$tmp/ended")" >&2; exit 1; }
    read -r script child _ < "$tmp/ready"
    if ! await 20 gone "$script" "$child"; then
        kill -KILL "$script" "$child" 2> /dev/null || :
        echo "check.sh: a program outlives SIG$2 to the first one ($1, $4)" >&2; exit 1
    fi
    [ "$status" = $((128 + $3)) ] || { echo "check.sh: SIG$2 gave status $status ($1, $4)" >&2; exit 1; }
}
signals() {
    for signal in "TERM 15" "HUP 1" "INT 2"; do
        # What this shell ignores, every program below it ignores as well.
        # shellcheck disable=SC2016
        if [ -n "$(sh -c 'kill -"$1" $$; echo ignored' sh "${signal% *}" 2> /dev/null || :)" ]; then
            echo "check.sh: SIG${signal% *} is ignored here, so its case was NOT RUN"; continue; fi
        # shellcheck disable=SC2086
        ended "$1" $signal grandchild "$ready; exec sleep 60"
    done
    # A program that does not end by itself is killed.
    ended "$1" TERM 15 child "trap '' TERM; $ready; while :; do sleep 1; done"
    # An ignored signal ends nothing, and another one still does.
    (trap '' HUP; ended "$1" TERM 15 grandchild "kill -HUP \$PPID \$HOST_FIRST; sleep 1; $ready; exec sleep 60")
}
run test & plain=$!
run checked
wait "$plain"
signals test
signals checked
contents
itself test
itself checked
moved test
moved checked

# A program without exactly one of each call is refused.
printf 'int main(void) { return 0; }\n' > "$tmp/none.c"
if sh toolchain/host/bind.sh "$tmp/none.c" "$tmp/bound.c" 2> "$tmp/err"; then
    echo "check.sh: bound a program without host calls" >&2; exit 1; fi
grep -q 'expected one host call named sys_spawn, found 0' "$tmp/err"
sh toolchain/host/windows/check.sh "$compiler"
echo "Host calls: 14 programs, 25 file operations, 20 within an open directory, 14 between two, exclusive and shared locks, an exit status, the environment, its own path, an embedded file, signals to a program with others below it and an unbound program refused"
