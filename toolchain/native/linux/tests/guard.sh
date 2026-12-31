#!/bin/sh
# Check on Linux that recursion without an end stops in the guard page, for
# frames of every kind: without slots, just below a page, one page, and
# many. Each writes only the lowest byte of its slot. The guard page is the
# smallest that a Linux has, so the guest needs pages of 4 KiB.
#   sh guard.sh BACKEND SYSROOT WORK
# RUN is the start of a command that runs a program there.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
backend=$1 sysroot=$2 work=$3
mkdir -p "$work"
[ "$(${RUN:-} getconf PAGESIZE)" = 4096 ] || { echo 'the guest has other pages than 4 KiB'; exit 1; }
sh "$here/join.sh" "$sysroot" compile -D_DEFAULT_SOURCE -O1 -Wall -Werror "$here/../../arm64/tests/guard.c" -o "$work/guard.o"
count=0
for size in 0 16 4048 4064 4080 4096 8176 8192 12288 16384 40000 65536 1000000; do
    {
        printf 'flow 2\nfunc 0 down 1 u64\nregs u64 u64 ptr\n'
        if [ "$size" -eq 0 ]; then printf 'slots -\nblock 0\n'; else printf 'slots %s\nblock 0\naddr 2 slot 0 0\nstore 2 0 0\n' "$size"; fi
        printf 'const 1 1\naddw 1 0 1\ncall 1 0 1\naddw 0 0 1\nret 0\nendfunc\n'
        printf 'func 1 main 0 void\nregs u64\nslots -\nblock 0\nrt - println\nconst 0 0\ncall 0 0 0\nrt - println\nret -\nendfunc\nentry 1\nend\n'
    } > "$work/flow"
    "$backend" < "$work/flow" > "$work/program.o"
    sh "$here/join.sh" "$sysroot" "$work/program.$size" "$work/program.o" "$work/guard.o"
    status=0
    ${RUN:-} "$work/program.$size" > "$work/got" 2>&1 < /dev/null || status=$?
    [ "$status" -eq 0 ] || { echo "guard: a frame with $size bytes: status $status, $(cat "$work/got")"; exit 1; }
    count=$((count + 1))
done
echo "$count programs stop in the guard page of 4 KiB"
