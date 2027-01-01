#!/bin/sh
# Check the native test harness.
#   check.sh [COMPILER]              (default target/toolchain/makoto-seed)
#   check.sh --built DIRECTORY [EMITTER RECIPE]
#                                    with the programs core-tests, cases,
#                                    tests and judge that were built before
#
# Every harness runs in the interpreter, and a shell script stands in for a
# compiled suite to check the judge. Both need no C. With EMITTER
# (core-emit-c) and RECIPE (native-recipe, both by their own build scripts)
# the stored suites are also compiled for this host and judged.
#
# cases/NAME holds the programs of the original harness's tests and some
# more, with the Core that the reference of revision 48cecfbf gives for them.
# native.txt holds the cases that its `kamotsu test --native` reports, and
# cases/c.txt the digest of the C that it generates for the suite. Both are
# missing where its policy refuses the program. Since that revision a shared
# mutex may be printed, which only `fixture` does.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
here=$root/toolchain/harness
tmp=$(mktemp -d "${TMPDIR:-/tmp}/harness-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "harness/check.sh: $*" >&2; exit 1; }

emitter=
recipe=
if [ "${1:-}" = --built ]; then
    [ "$#" = 2 ] || [ "$#" = 4 ] || fail "usage: check.sh --built DIRECTORY [EMITTER RECIPE]"
    bin=$(CDPATH='' cd "$2" && pwd -P)
    if [ "$#" = 4 ]; then emitter=$3 recipe=$4; fi
else
    bin=$tmp/bin
    mkdir "$bin"
    sh "$here/build.sh" "${1:-target/toolchain/makoto-seed}" "$bin/core-tests"
    sh "$here/build.sh" --cases "${1:-target/toolchain/makoto-seed}" "$bin/cases" "$bin/tests"
    sh "$here/build.sh" --judge "${1:-target/toolchain/makoto-seed}" "$bin/judge"
fi
cd "$root"

# A limit of processor time, so that a busy machine is no failure.
limited() { seconds=$1; shift; (ulimit -t "$seconds"; exec "$@") < /dev/null; }
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1 ;; esac
if [ -n "$windows" ]; then
    timeout --version 2> /dev/null | grep coreutils > /dev/null || fail "no timeout program of the GNU coreutils"
    # The shell of Git has no such limit. This counts elapsed time, so it gives
    # ten times as much.
    limited() { seconds=$1; shift; timeout $((10*seconds)) "$@" < /dev/null; }
fi
hex() { od -An -v -tx1 | tr -d ' \n'; }
digest() { if command -v sha256sum > /dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1; }

limited 60 "$bin/tests" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "unit tests"; }

# The options of a program with fixed inputs, and the program of a second set.
options_of() { if [ -f "$here/cases/$1/world.json" ]; then echo "--world $here/cases/$1/world.json"; fi; }
# The [runtime] table of a program, as the driver passes it to core-emit-c.
runtime_of() { if [ "$1" = tasks ]; then echo "--workers 4 --stack-kib 256"; fi; }
source_of() { echo "$here/cases/${1%-nul}"; }

core_of() { set -- "${1%-nul}"; if [ -f "$here/cases/$1/core.json" ]; then echo "$here/cases/$1/core.json"; else echo "crates/makoto-core/tests/golden/$1.core.json"; fi; }

# One line for each case: kind, name, end, status, fault or -, error stream
# and output, or the reason of a case without a harness.
lines() {
    sed 's/{"end":"/\
/g' "$1" | awk 'NR > 1 {
        end = $0; sub(/".*/, "", end)
        fault = "-"; if (match($0, /"fault":"[^"]*"/)) fault = substr($0, RSTART+9, RLENGTH-10)
        match($0, /"kind":"[^"]*"/); kind = substr($0, RSTART+8, RLENGTH-9)
        match($0, /"name":"[^"]*"/); name = substr($0, RSTART+8, RLENGTH-9)
        if (match($0, /"why":".*"[}]/)) { why = substr($0, RSTART+7, RLENGTH-9); print kind, name, end, why; next }
        match($0, /"status":[0-9]*/); status = substr($0, RSTART+9, RLENGTH-9)
        match($0, /"stderr":"[^"]*"/); err = substr($0, RSTART+10, RLENGTH-11)
        match($0, /"stdout":"[^"]*"/); out = substr($0, RSTART+10, RLENGTH-11)
        print kind, name, end, status, fault, (err == "" ? "-" : err), (out == "" ? "-" : out)
    }'
}

# suite NAME DIRECTORY [options]: write the suite of a stored program
suite() {
    name=$1 dir=$2
    shift 2
    mkdir "$dir"
    limited 300 "$bin/core-tests" "$(core_of "$name")" "$dir" "$@" 2> "$tmp/err" || { cat "$tmp/err" >&2; fail "$name: no suite"; }
    lines "$dir/cases.json" > "$dir/lines"
}

# The cases are those of the reference, and each harness does in the
# interpreter what its case says.
programs="heap put count wide large block history keep fixture records fault pick router
    slice numbers array list vectors linear handles shapes nominal scalar-text codec divrem fill ledger mask search transfer
    tasks world world-nul"
total=0
for name in $programs; do
    dir=$tmp/$name
    # The path of the repository has no spaces.
    # shellcheck disable=SC2046
    suite "$name" "$dir" $(options_of "$name")
    if [ -f "$here/cases/$name/native.txt" ]; then
        awk '$3 == "skipped" || $3 == "open" { print; next } { print $1, $2, "agrees" }' "$dir/lines" > "$dir/list"
        cmp "$dir/list" "$here/cases/$name/native.txt" || fail "$name: other cases than the reference"
    fi
    grep -v '^[a-z]* [^ ]* skipped' "$dir/lines" > "$dir/built" || true
    count=$(grep -c . "$dir/built" || true)
    [ "$count" = "$(grep -c . "$dir/ids" || true)" ] || fail "$name: not one harness for each case"
    if [ "$count" = 0 ]; then [ ! -e "$dir/suite.json" ] || fail "$name: a suite without cases"; continue; fi
    # shellcheck disable=SC2046
    limited 300 "$bin/cases" run "$dir/suite.json" "$dir/ids" $(options_of "$name") > "$dir/run" || fail "$name: the suite does not run"
    awk '{ if ($3 == "fault") print "fault:" $5, $6, $7; else print $3, $6, $7 }' "$dir/built" > "$dir/want"
    cut -d ' ' -f 1,3,4 "$dir/run" > "$dir/have"
    cmp "$dir/have" "$dir/want" || fail "$name: a harness does something else than its case"
    total=$((total+count))
done

# A harness may write, and allocates only if it builds an owner or its case
# allocates. The entry point and the functions before it stay as they were.
effects() { grep -o '"effects":\[[^]]*\]' "$tmp/$1/suite.json" | sed -n "$(($2+1))p"; }
for line in 'heap 1 "Io","Alloc"' 'heap 2 "Io"' 'keep 1 "Io","Alloc"' 'keep 2 "Io"'; do
    set -- $line
    [ "$(effects "$1" "$(sed -n "$2p" "$tmp/$1/ids")")" = "\"effects\":[$3]" ] || fail "$1: other effects of case $2"
done
entry() { grep -o '"entry":[0-9]*' "$1"; }
for name in heap keep pick; do [ "$(entry "$tmp/$name/suite.json")" = "$(entry "$(core_of $name)")" ] || fail "$name: another entry point"; done

# What the original's tests state about these programs.
grep -v '^#' "$here/cases/facts.txt" > "$tmp/facts"
while read -r name position allocations text; do
    line=$(sed -n "$((position+1))p" "$tmp/$name/run")
    want=$(printf '%s\n#makoto-observations result=%s' "${text%%|*}" "${text#*|}" | hex)
    [ "$line" = "return $allocations - $want" ] || fail "$name case $position: $line"
done < "$tmp/facts"
[ "$(sed -n 1p "$tmp/fault/run" | cut -d ' ' -f 1,3,4)" = "fault:main::fails_after_output#s1.unreachable.1 - $(printf before | hex)" ] || fail "fault: $(sed -n 1p "$tmp/fault/run")"

# 65535 bytes, printed by a loop.
[ "$(cut -d ' ' -f 4 "$tmp/block/run" | wc -c | tr -d ' ')" -gt 262000 ] || fail "block: $(cut -c 1-200 "$tmp/block/run")"
[ "$(wc -c < "$tmp/block/suite.json")" -lt 20000 ] || fail "block: its suite is too large"

# Each failed allocation stops a harness before it calls the function.
for name in history keep; do
    sed -n 1p "$tmp/$name/ids" > "$tmp/first"
    for n in 1 2 3; do
        line=$(limited 60 "$bin/cases" run "$tmp/$name/suite.json" "$tmp/first" --alloc-fail-at $n)
        case $line in "fault:main::harness_"*".unreachable."*" $n - -") ;; *) fail "$name: allocation $n: $line" ;; esac
    done
done
# The records of the first owner's operation: one for each payload type.
[ "$(grep -o '"BoxTryNew"' "$tmp/history/suite.json" | wc -l | tr -d ' ')" = 2 ] || fail "history: not two records of box_try_new"

limited 60 "$bin/cases" altered "$here/cases" > "$tmp/altered" || fail "altered examples"
diff "$here/cases/altered.txt" "$tmp/altered" || fail "altered examples"

# The command itself. No file is written without a verdict.
answers() {
    want=$1 line=$2
    shift 2
    status=0
    limited 60 "$bin/core-tests" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != "$want" ] || ! grep -F -e "$line" "$tmp/err" > /dev/null; then cat "$tmp/err" >&2; fail "core-tests $*: status $status, or not: $line"; fi
}
mkdir "$tmp/none"
mask=$(core_of mask)
answers 2 'usage: core-tests' "$mask"
answers 2 'unknown option --platform' "$mask" "$tmp/none" --platform beos
answers 2 'error[K0001]: --alloc-fail-at counts allocations from 1' "$mask" "$tmp/none" --alloc-fail-at 0
answers 2 'not a Core program' "$here/check.sh" "$tmp/none"
sed 's/"entry":[0-9]*/"entry":0/' "$mask" > "$tmp/bad.json"
answers 1 'the program is not well-formed Core' "$tmp/bad.json" "$tmp/none"
answers 1 'cannot write ' "$mask" "$tmp/mask"
answers 3 "test main::first: the interpreter reached no verdict (the world's \`random_hex\` bytes are exhausted)" "$(core_of world)" "$tmp/none" --world "$here/cases/world/short.json"
[ -z "$(ls "$tmp/none")" ] || fail "files without a verdict"

# The judge, with a script instead of a compiled suite. It must accept three
# cases and refuse other bytes, another fault, a signal, a run that does not
# end and one that does not stop printing.
stand=$here/cases/judge
judge() {
    want=$1 cases=$2 program=$3 place=$4 mode=$5 limit=$6 sources=$7 form=$8
    mkdir "$place"
    touch "$place/here"
    status=0
    "$bin/judge" "$cases" "$program" "$place" "$mode" "$limit" "$sources" "$form" > "$tmp/out" 2> "$tmp/err" < /dev/null || status=$?
    cat "$tmp/out" "$tmp/err" > "$tmp/both"
    [ "$status" = "$want" ] || { cat "$tmp/both" >&2; fail "judge $cases: status $status"; }
}
if [ -n "$windows" ]; then echo "native harness: the judge of a script was NOT RUN on Windows, which starts no script as a program"
else
    judge 1 "$stand/cases.json" "$stand/program.sh" "$tmp/stand" native 20000 "$stand" human
    diff "$stand/expected.txt" "$tmp/both" || fail "judge: another report"
    judge 1 "$stand/cases.json" "$stand/program.sh" "$tmp/stand-json" native 20000 "$stand" json
    grep -v '"kind":"\(status\|diagnostic\)"' "$tmp/out" > "$tmp/judged"
    diff "$stand/records.txt" "$tmp/judged" || fail "judge: other records"
fi
judge 3 "$stand/cases.json" "$tmp/absent" "$tmp/stand-absent" native 20000 "$stand" human
grep -F 'error[K0002]: cannot run the native harness: ' "$tmp/both" > /dev/null || fail "judge: a missing program"
# A report that lost a part is no verdict.
sed 's/"status":0,//' "$stand/cases.json" > "$tmp/bad.json"
judge 2 "$tmp/bad.json" "$stand/program.sh" "$tmp/stand-bad" native 20000 "$stand" human

# Cases that cannot run are no disagreements, and do not agree.
sed 's/{"end":"[^"]*","kind":\("[a-z]*"\),"name":\("[^"]*"\),"span":\({[^}]*}\),"status":[0-9]*,"stderr":"[^"]*","stdout":"[^"]*"/{"end":"skipped","kind":\1,"name":\2,"span":\3,"why":"no harness"/g' \
    "$tmp/pick/cases.json" > "$tmp/skipped.json"
judge 0 "$tmp/skipped.json" "$tmp/absent" "$tmp/stand-skipped" native 20000 "$here/cases/pick" human
grep -F ' 0 agree with the interpreter, 0 disagree, 3 not run natively' "$tmp/both" > /dev/null || { cat "$tmp/both" >&2; fail "judge: skipped cases"; }

echo "native harness: $total harnesses of stored programs, altered examples$([ -n "$windows" ] || echo ' and the judge')"
[ -n "$emitter" ] || exit 0

# The C for macOS is the reference's. Then compile the stored suites with
# every runtime check for this host and judge them.
case $(uname -s) in
    Darwin) platform=macos ;;
    Linux) platform=linux ;;
    MINGW*|MSYS*|CYGWIN*) platform=windows ;;
    *) fail "no recipe for this host" ;;
esac
needs_of() { if grep -E 'mk_host_|mk_rt_' "$1" > /dev/null; then echo 1; else echo 0; fi; }
native=0
same=0
for name in $programs; do
    dir=$tmp/$name
    [ -s "$dir/ids" ] || continue
    set --
    while read -r id; do set -- "$@" --case "$id"; done < "$dir/ids"
    # shellcheck disable=SC2046
    set -- "$@" $(options_of "$name") $(runtime_of "$name")
    "$emitter" "$dir/suite.json" "$@" --platform macos > "$dir/suite.c" || fail "$name: no C"
    want=$(sed -n "s/^$name //p" "$here/cases/c.txt")
    if [ -n "$want" ]; then
        # The clock in nanoseconds is younger than the reference.
        sed '/^int64_t mk_test_os_steady_ns(void) {$/,/^$/d' "$dir/suite.c" > "$dir/older.c"
        [ "$(digest "$dir/older.c")" = "$want" ] || fail "$name: other C than the reference"
        same=$((same+1))
    fi
    if [ $platform != macos ]; then "$emitter" "$dir/suite.json" "$@" --platform $platform > "$dir/suite.c" || fail "$name: no C"; fi
    "$recipe" build checked "$(needs_of "$dir/suite.c")" "$dir/built.d" < "$dir/suite.c" > "$dir/program" || { cat "$dir/program" >&2; fail "$name: no program"; }
    program=$(sed -n 1p "$dir/program")
    chmod 755 "$program"
    judge 0 "$dir/cases.json" "$program" "$dir/work" native 600000 "$(source_of "$name")" human
    count=$(grep -c . "$dir/ids")
    grep -F " $count agree with the interpreter, 0 disagree, " "$tmp/both" > /dev/null || { cat "$tmp/both" >&2; fail "$name: not $count agree"; }
    native=$((native+count))
done
"$emitter" "$tmp/pick/suite.json" --case 4294967295 --platform macos > "$tmp/out" 2>&1 && fail "a suite of a function that does not exist"
"$emitter" "$tmp/pick/suite.json" --platform macos > "$tmp/out" 2>&1 && fail "a suite of no function"
echo "native harness: $same suites have the reference's C, and $native compiled cases agree with the interpreter"

# A wrong expectation about a compiled program is a disagreement. These are
# the checks of the original's test for Linux, and a changed byte.
wrong() {
    label=$1 name=$2 cases=$3 total=$4 text=$5
    cmp "$cases" "$tmp/$name/cases.json" > /dev/null && fail "$label: nothing changed"
    judge 1 "$cases" "$(sed -n 1p "$tmp/$name/program")" "$tmp/wrong-$label" native 600000 "$here/cases/$name" human
    if ! grep -F " $total, 0 not run" "$tmp/both" > /dev/null || ! grep -F -e "$text" "$tmp/both" > /dev/null; then cat "$tmp/both" >&2; fail "$label: another report"; fi
}
other=$tmp/other.json
sed 's/\(.*"stdout":"[0-9a-f]*\)39"/\138"/' "$tmp/pick/cases.json" > "$other"
wrong byte pick "$other" "2 agree with the interpreter, 1 disagree" 'observations differ:'
sed 's/#s1.unreachable/#s2.unreachable/' "$tmp/fault/cases.json" > "$other"
wrong identity fault "$other" "1 agree with the interpreter, 1 disagree" 'and fault record `main::fails_after_output#s1.unreachable.1`'
sed 's/"stdout":"6265666f7265"/"stdout":"6265666f726500"/' "$tmp/fault/cases.json" > "$other"
wrong output fault "$other" "1 agree with the interpreter, 1 disagree" 'output before the fault differs:'
sed 's/^{"cases":\[\(.*\)\],"files"/{"cases":[\1,\1],"files"/' "$tmp/fault/cases.json" > "$other"
wrong position fault "$other" "2 agree with the interpreter, 2 disagree" 'the native run ended with status Some(2) and'
echo "native harness: wrong expectations are disagreements"

# The whole entry point of examples/parallel-map as a release: its map of
# 65535 words runs in parallel. toolchain/interp/check.sh has the same stored
# Core end with status 0 and without output in the interpreter.
parallel=toolchain/interp/cases/coverage/parallel_map.core.json
tune=portable
case $(uname -m) in arm64|aarch64) tune=arm64 ;; esac
"$emitter" "$parallel" --release --tune $tune > "$tmp/parallel.c" || fail "no release C of the parallel map"
[ $platform != macos ] || grep -F dispatch_apply_f "$tmp/parallel.c" > /dev/null || fail "the map is not parallel"
"$recipe" build release 0 "$tmp/parallel.d" < "$tmp/parallel.c" > "$tmp/parallel.txt" || { cat "$tmp/parallel.txt" >&2; fail "no release of the parallel map"; }
program=$(sed -n 1p "$tmp/parallel.txt")
chmod 755 "$program"
status=0
env -i "$program" > "$tmp/out" 2> "$tmp/err" < /dev/null || status=$?
[ "$status" = 0 ] && [ ! -s "$tmp/out" ] && [ ! -s "$tmp/err" ] || { cat "$tmp/out" "$tmp/err" >&2; fail "the parallel map ends with status $status"; }
echo "native harness: the whole parallel map ends as in the interpreter"

# Some of the programs instrumented. `tasks` runs on several threads and
# `world` takes a step of the scheduler, both with the host runtime.
instrumented() {
    want=$1 kind=$2 name=$3 source=$4 label=$5
    case $kind in address) mode=asan ;; thread) mode=tsan ;; *) mode=native ;; esac
    "$recipe" build "$kind" "$(needs_of "$source")" "$tmp/$label.d" < "$source" > "$tmp/$label.txt" || { cat "$tmp/$label.txt" >&2; fail "$label: no $kind build of $name"; }
    chmod 755 "$(sed -n 1p "$tmp/$label.txt")"
    judge "$want" "$tmp/$name/cases.json" "$(sed -n 1p "$tmp/$label.txt")" "$tmp/$label" $mode 600000 "$(source_of "$name")" human
}
if [ $platform = windows ]; then
    echo "native harness: the address and thread sanitizers were NOT RUN on Windows"
    exit 0
fi
if [ $platform = linux ]; then
    for kind in address thread; do
        "$recipe" build $kind 0 "$tmp/refused.d" < "$tmp/pick/suite.c" > "$tmp/out" 2>&1 && fail "a $kind build on Linux"
        grep -F 'the static Linux recipe cannot run a sanitizer build' "$tmp/out" > /dev/null || { cat "$tmp/out" >&2; fail "$kind: another refusal"; }
    done
    echo "native harness: no sanitizer build on Linux"
    exit 0
fi
clean=0
for kind in address thread; do
    for name in pick vectors heap tasks world; do
        instrumented 0 $kind $name "$tmp/$name/suite.c" "$kind-$name"
        count=$(grep -c . "$tmp/$name/ids")
        grep -F " $count agree with the interpreter, 0 disagree, " "$tmp/both" > /dev/null || { cat "$tmp/both" >&2; fail "$kind $name: not $count agree"; }
        clean=$((clean+count))
    done
done
# Allocations that are one byte short. The first case of `vectors` writes past
# one. Its output stays the same, so only the address sanitizer shows it.
short=$tmp/short.c
sed 's/return calloc(1, size ? (size_t)size : 1);/return calloc(1, size ? (size_t)size-1 : 1);/' "$tmp/vectors/suite.c" > "$short"
cmp "$short" "$tmp/vectors/suite.c" > /dev/null && fail "no allocation to shorten"
instrumented 0 checked vectors "$short" short-plain
instrumented 1 address vectors "$short" short-address
if ! grep -F ' 2 agree with the interpreter, 1 disagree, 0 not run' "$tmp/both" > /dev/null || ! grep -F 'AddressSanitizer: heap-buffer-overflow' "$tmp/both" > /dev/null; then
    cat "$tmp/both" >&2; fail "the address sanitizer's finding"
fi
echo "native harness: $clean instrumented cases agree, and a write past an allocation is a disagreement"
