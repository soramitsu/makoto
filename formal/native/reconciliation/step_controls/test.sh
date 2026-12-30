#!/bin/sh
# Check replay proposals, changed wire records and control verdicts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/step_controls
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

# Two active records followed by 98 empty records. The first contains
# flags and a high register half. The second changes read to write.
zeros() { dd if=/dev/zero bs="$1" count=1 2>/dev/null; }
{
    zeros 12
    printf '\014\001\000\002'
    zeros 21
    printf '\040'
    zeros 8
    printf '\042'
    zeros 8
    zeros 12
    printf '\014\001\001\000'
    zeros 21
    zeros 1568
} >prefix
test "$(digest prefix)" = 767ceb039d6f3f1f44803237cf1a59ef85516b967919e10875afa6750a34b416
"$bin" damaged prefix >trials
test "$(wc -l <trials)" -eq 20
test "$(digest trials)" = c89a11d59d44dd04480f7bf7dc67b38badd4728e5f87ebebb9966854e80e2478
zeros 25 >short
reject 'missing record prefix' damaged short
zeros 1600 >bad
reject 'mutation outside record' damaged bad
{ dd if=prefix bs=55 count=1 2>/dev/null; zeros 1584; } >missing
reject 'incomplete mutation coverage' damaged missing

verdicts=$fixtures/verdicts.json
"$bin" verdicts prefix "$verdicts" >accepted
printf '\n' >>accepted
cmp "$fixtures/expected.json" accepted
printf '[[1,"step 0 PC 0x1234: next PC",false]]' >first
test "$("$bin" pending prefix first)" = pending
reject 'wrong replay verdict count' verdicts prefix first
sed 's/step 0/step 1/' first >bad
reject 'unexpected verdict: next' pending prefix bad
for change in 's/false/true/' 's/next PC/fetched word/' 's/^\[\[1/[[0/' 's/^\[\[1/[[-1/'; do
    sed "$change" "$verdicts" >bad
    reject 'unexpected verdict: next' verdicts prefix bad
done

"$bin" stimuli >inputs
grep -Fq '"fifo","link","empty","large"' inputs
"$bin" archive "$fixtures/archive.json"
sed 's/changed control/unchanged/' "$fixtures/archive.json" >bad
reject 'unexpected archive control verdict' archive bad
sed 's/105/104/' "$fixtures/archive.json" >bad
reject 'different private snapshot' archive bad
zeros 8260 >entry
zeros 2720 >./tail
"$bin" callers "$fixtures/callers.json" entry entry tail tail
reject 'different entry records' callers "$fixtures/callers.json" entry short tail tail
reject 'different caller bytes' callers "$fixtures/callers.json" entry entry tail short
sed 's/20069945/20069946/' "$fixtures/callers.json" >bad
reject 'wrong caller position' callers bad entry entry tail tail
sed 's/bad entry packet bounds/passed/' "$fixtures/callers.json" >bad
reject 'unexpected entry control verdict' callers bad entry entry tail tail

# Check the complete pinned observer header alongside four runtime hooks.
adapter=$here/../vector_continuous.h
model=$here/../vector_sail.c
trace=$here/../vector_trace.h
runtime=$fixtures/observer.c
"$bin" instrument "$adapter" "$model" "$trace" "$runtime" >observer
test "$(digest observer)" = e49a8447d9399a1017eee04557f6c3d7eb28f6d7e04a245b1371ef8a3ab518bc
reject 'changed observer vector_continuous.h' instrument bad "$model" "$trace" "$runtime"
reject 'changed observer vector_sail.c' instrument "$adapter" bad "$trace" "$runtime"
reject 'changed observer vector_trace.h' instrument "$adapter" "$model" bad "$runtime"
reject 'changed Sail runtime' segmented "$runtime"
for change in '/trace_access/d' '/trace_access/p'; do
    sed "$change" "$runtime" >bad
    reject 'unexpected observer source:   trace_access(address, true);' instrument "$adapter" "$model" "$trace" bad
done

# Refuse malformed replay inputs before producing a partial schedule or result.
zeros 4992 >state
zeros 4 >pc
reject 'invalid replay boundary' history state pc
mkdir 0
cp state 0/out
cp pc 0/pc.bin
reject 'invalid segment 0 memory.bin' recording .
printf a >0/memory.bin
reject 'invalid replay boundary' recording .
zeros 96 >publication
printf '911' >size
printf '13958643712 50923864 418392 217952040 18993364 911\n' >totals
printf '%0192d' 0 >hex
for change in 's/13958643712/0/' 's/18993364/0/' 's/18993364/1946787964/' 's/911/912/' 's/$/ 1/'; do
    sed "$change" totals >bad
    reject 'wrong step totals' publication bad size publication hex state
done
reject 'wrong publication' publication totals size publication bad state
reject 'wrong history size' publication totals size publication hex state

if test -n "${MAKOTO_TEST_STEP_HISTORY:-}"; then
    # A compact synthetic history with the full 20,069,979 PC records.
    { zeros 8; printf '\300\047\011\000\000\000\000\000'; zeros 4976; } >state
    { zeros 8; printf '\133\106\015\000\000\000\000\000'; zeros 4976; } >last
    zeros 2400000 >pc
    zeros 3479916 >./tail
    set --
    while test "$#" -lt 64; do set -- "$@" state pc; done
    "$bin" history "$@" last tail >schedule
    pin=67a15a020c2217927ac48d153d643c081ef43ff8385272cd15ea0ad4b16a2cde
    test "$(digest schedule)" = "$pin"
    "$bin" publication totals size publication hex schedule >report
    grep -Fq "\"schedule_sha256\":\"$pin\"" report
    reject 'wrong history size' history "$@" state pc
fi
echo 'Checked observer instrumentation, schedule boundaries and Lean result controls.'
