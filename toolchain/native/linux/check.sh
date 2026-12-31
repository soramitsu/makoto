#!/bin/sh
# Check the native backend for Linux on ARM64.
#   sh check.sh SEED SYSROOT WORK [PART...]
# SEED is the Makoto bootstrap compiler for this host, and SYSROOT comes
# from sysroot.sh. RUN is the start of a command that runs a command on
# Linux for ARM64 with the same streams and status, such as
#   RUN='sh toolchain/native/linux/tests/guest.sh INSTANCE'
# for a Lima guest. WORK must have the same name there. On such a Linux RUN
# is empty. Everything is built here, and the guest needs only a shell and
# the usual small tools. The parts are
#   objects   ELF objects against the expected fields and the Mach-O ones
#   linking   what link.sh, verify.sh and build.sh accept and refuse
#   refusals  changed executables and objects
#   runtime   input, output and faults of the runtime against the seed's C
#   programs  the programs of ../check.sh against the seed's C
#   faults    classes and positions of faults, and stacks that run out
#   compiler  whole compilers: the pinned C, and the native tools themselves
#   mutations errors in the backend, which the parts above have to notice
# and all of them run by default, at the same time. JOBS limits the parallel
# jobs of each (3 by default). GENERATED and FIRST are those of ../check.sh.
# KEEP=1 uses the tools and cases that WORK has already. NICE is the priority
# to run at, 10 by default.
set -eu
[ "$#" -ge 3 ] || { sed -n '2,23s/^# \{0,1\}//p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
native=$here/..
seed=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
sysroot=$(CDPATH='' cd "$2" && pwd -P)
mkdir -p "$3"
work=$(CDPATH='' cd "$3" && pwd -P)
shift 3
[ "$#" -gt 0 ] || set -- objects linking refusals runtime programs faults compiler mutations
JOBS=${JOBS:-3} RUN=${RUN:-}
export JOBS RUN
tools=$work/tools cases=$work/cases tests=$here/tests
trap 'exit 1' HUP INT TERM
renice -n "${NICE:-10}" $$ > /dev/null 2>&1 || true
[ "$($RUN uname -sm)" = 'Linux aarch64' ] || { echo 'RUN does not reach a Linux for ARM64' >&2; exit 2; }
echo visible > "$work/visible"
[ "$($RUN cat "$work/visible" 2> /dev/null)" = visible ] || { echo "$work is not visible on Linux" >&2; exit 2; }

if [ -z "${KEEP:-}" ] || [ ! -f "$tools/done" ]; then
    rm -rf "$tools"
    mkdir -p "$tools"
    echo 'flow arm64 arm64-linux native-linux' | tr ' ' '\n' |
        xargs -P "$JOBS" -I NAME sh "$native/build.sh" NAME "$seed" "$tools"
    for name in same tamper; do cc -std=c11 -O1 -Wall -Wextra -Werror "$tests/$name.c" -o "$tools/$name"; done
    sh "$here/build.sh" "$sysroot" "$tools/runtime.o"
    sh "$here/build.sh" "$sysroot" "$tools/faults.o" "$native/runtime/tests/faults.c"
    sh "$tests/join.sh" "$sysroot" compile -D_DEFAULT_SOURCE -O1 -Wall -Werror "$native/tests/heap.c" -o "$tools/heap.o"
    "$tools/arm64-linux" < "$native/runtime/tests/program.flow" > "$tools/program.o"
    : > "$tools/done"
fi
collect() {
    [ ! -f "$cases/done" ] || return 0
    rm -rf "$cases"
    mkdir -p "$cases"
    sh "$native/tests/collect.sh" "$seed" "$cases" "$work" "${FIRST:-1}" "${GENERATED:-60}"
    : > "$cases/done"
}
[ -n "${KEEP:-}" ] || rm -rf "$cases"

runtime() {
    dir=$work/runtime
    rm -rf "$dir"
    mkdir -p "$dir"
    sh "$tests/join.sh" "$sysroot" compile -O1 -Wall -Wextra -Werror -fno-builtin -fno-stack-protector \
        -fno-unwind-tables -fno-asynchronous-unwind-tables "$native/runtime/tests/entry.c" -o "$dir/entry.o"
    "$seed" < "$native/runtime/tests/entry.mkt" > "$dir/seed.c"
    sh "$tests/join.sh" "$sysroot" compile -O1 -w "$dir/seed.c" -o "$dir/seed.o"
    sh "$tests/join.sh" "$sysroot" "$dir/reference" "$dir/seed.o"
    sh "$tests/join.sh" "$sysroot" "$dir/entry" "$dir/entry.o" "$tools/runtime.o"
    sh "$tests/join.sh" "$sysroot" "$dir/faults" "$dir/entry.o" "$tools/faults.o"
    cp "$native/runtime/tests/behaviour.sh" "$dir/"
    # A directory of the guest itself, because some of these runs need the
    # file system to behave as on a disk.
    $RUN sh -c 'work=$(mktemp -d) && sh "$1/behaviour.sh" "$1/reference" "$1/entry" "$1/faults" "$work"; status=$?; rm -rf "$work"; exit $status' sh "$dir" < /dev/null
}

programs() {
    dir=$work/programs
    rm -rf "$dir"
    mkdir -p "$dir"
    expected=0
    for kind in run generated taken; do
        set -- $(ls "$cases/$kind" | grep -v '\.input$')
        expected=$((expected + $#))
        printf "$cases/$kind/%s\\0" "$@" |
            xargs -0 -P "$JOBS" -n 6 sh "$tests/make.sh" "$kind" "$seed" "$tools" "$sysroot" "$dir"
    done > "$work/made.log"
    if grep '^FAIL' "$work/made.log" || [ "$(grep -c '^made\|^skip' "$work/made.log")" -ne "$expected" ]; then return 1; fi
    cp "$tests/run.sh" "$native/tests/compare.sh" "$work/"
    $RUN sh -c 'printf "%s\0" "$1"/programs/* | xargs -0 -P "$2" -n 8 sh "$1/run.sh" "$1/compare.sh"' sh "$work" "$JOBS" < /dev/null > "$work/run.log"
    if grep '^FAIL' "$work/run.log" || [ "$(grep -c '^ok' "$work/run.log")" -ne "$(ls "$dir" | wc -l)" ]; then return 1; fi
    awk '$1 == "made" { functions += $4; probed += $6; objects++ } $1 == "skip" { skipped[$2]++ }
        END { printf "%d objects say what the Mach-O objects say, with %d functions, %d of them with other probes\n", objects, functions, probed
            printf "%d generated programs left out because the seed refuses them, %d programs of the core tests refused\n", skipped["generated"], skipped["taken"] }' "$work/made.log"
    awk '{ n++; faults += $7 == "101,"; bytes += $4; many += $8; if ($8) heaps++ } /released in another order$/ { orders++ }
        END { printf "%d programs agree with the C on Linux, %d of them stop with a fault and %d allocate, %d bytes of output, %d allocations\n", n, faults, heaps, bytes, many
            printf "%d of them release the same blocks in another order\n", orders }' "$work/run.log"
}

faults() {
    # The programs have to be in a directory that the guest sees.
    mkdir -p "$work/faults" "$work/faults/tools"
    for name in flow arm64 runtime.o; do ln -sf "$tools/$name" "$work/faults/tools/$name"; done
    ln -sf "$tools/arm64-linux" "$work/faults/tools/arm64"
    LINK="sh $tests/join.sh $sysroot" FAULTS=$tools/faults.o TMPDIR=$work/faults sh "$native/tests/classes.sh" "$work/faults/tools"
    LINK="sh $tests/join.sh $sysroot" TMPDIR=$work/faults sh "$native/tests/deep.sh" "$work/faults/tools"
    sh "$tests/guard.sh" "$tools/arm64-linux" "$sysroot" "$work/guard"
}

part() {
    case $1 in
        objects) sh "$tests/objects.sh" "$tools/arm64" "$tools/arm64-linux" "$tools/same" "$sysroot" "$work/objects" ;;
        linking) rm -rf "$work/linking"; sh "$tests/linking.sh" "$sysroot" "$tools/tamper" "$tools/program.o" "$tools/runtime.o" "$work/linking" ;;
        refusals) rm -rf "$work/refusals"; sh "$tests/refusals.sh" "$sysroot" "$tools/tamper" "$tools/program.o" "$tools/runtime.o" "$work/refusals" ;;
        runtime | programs | faults) "$1" ;;
        compiler) sh "$tests/compiler.sh" "$seed" "$tools" "$sysroot" "$cases" "$work/compiler" ;;
        mutations) sh "$tests/mutations.sh" "$seed" "$tools" "$sysroot" "$work/mutations" ;;
        *) echo "check.sh: no part $1" >&2; return 1 ;;
    esac
}
# All parts at once, each in a shell of its own, so that a failed command
# ends only its part. Two of them wait for the cases.
start() {
    rm -f "$work/$1.status"
    (
        status=0
        (set -e; part "$1") > "$work/$1.log" 2>&1 & wait $! || status=$?
        echo "$status" > "$work/$1.status"
    ) &
}
later=
for name do
    case $name in programs | compiler) later="$later $name" ;; *) start "$name" ;; esac
done
if [ -n "$later" ]; then
    (set -e; collect) & wait $! || { echo 'the cases are incomplete' >&2; exit 1; }
    for name in $later; do start "$name"; done
fi
wait
bad=
for name do
    echo "== $name"
    cat "$work/$name.log"
    [ "$(cat "$work/$name.status" 2> /dev/null)" = 0 ] || { echo "FAILED: $name"; bad="$bad $name"; }
done
[ -z "$bad" ] || { echo "FAILED:$bad. The logs are in $work." >&2; exit 1; }
echo 'The native backend for Linux on ARM64 passes.'
