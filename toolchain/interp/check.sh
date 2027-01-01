#!/bin/sh
# Check the reference interpreter for Core.
# usage: check.sh [--quick] [COMPILER]   (default target/toolchain/makoto-seed)
#
# --quick leaves out the operators at every pair of 8-bit operands.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
quick=
if [ "${1:-}" = --quick ]; then quick=1; shift; fi
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-run.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "interp/check.sh: $*" >&2; exit 1; }
# The messages name files, so the shell of Git for Windows must not give the
# programs other paths than it compares with. It has no limit of processor time.
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1; tmp=$(cygpath -m -- "$tmp") ;; esac
here=toolchain/interp
std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$m"; done
for m in big heap types code eval sched body world state builtin exec run record report cover options show cases candidate normal model contract admit; do
    modules="$modules $here/int_$m"
done
sh "$here/build.sh" "$compiler" "$tmp/core-run"
sh toolchain/build-tool.sh "$compiler" $here/cases.mkt "$tmp/core-cases" --tests "$tmp/tests" \
    --std "$std" -- $modules $here/int_facts $here/int_operators $here/int_tests

# Run a command with a limit of processor time, so that a computation that does
# not end is a failure and a busy machine is not.
bounded() {
    seconds=$1; shift
    (ulimit -t "$seconds"; exec "$@")
}
if [ -n "$windows" ]; then
    timeout --version 2> /dev/null | grep coreutils > /dev/null || fail "no timeout program of the GNU coreutils"
    # This counts elapsed time, so it gives ten times as much.
    bounded() { seconds=$1; shift; timeout $((10*seconds)) "$@"; }
fi
limited() { bounded "$@" < /dev/null; }

limited 20 "$tmp/tests" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "unit tests"; }

# What the reference's own tests state about its programs, and measures worked
# out by hand. The programs of layout.txt have types of exponential size.
for file in $here/cases/*.txt; do
    case $file in */layout.txt) seconds=5 ;; *) seconds=60 ;; esac
    limited $seconds "$tmp/core-cases" check "$file" || fail "$file (limit: $seconds s of processor time)"
done

# Integer operators against a second model.
limited 60 "$tmp/core-cases" operators || fail "operators"
if [ -z "$quick" ]; then limited 600 "$tmp/core-cases" operators bytes || fail "operators at every pair of bytes"; fi

# Every #[test] function and companion example of the stored programs, with
# the counts that the reference prints for them.
golden=crates/makoto-core/tests/golden
while read -r name count; do
    limited 300 "$tmp/core-run" test "$golden/$name.core.json" > "$tmp/out" 2> "$tmp/err" || {
        cat "$tmp/out" "$tmp/err" >&2; fail "$name"; }
    grep "$count of $count tests and examples passed" "$tmp/out" "$tmp/err" > /dev/null || {
        cat "$tmp/out" "$tmp/err" >&2; fail "$name: not $count tests"; }
done < $here/cases/golden.counts

# A task that parks in a function it called has other frames when it ends, and
# the next test starts with none of them. The reference passes the same tests.
limited 60 "$tmp/core-run" test $here/cases/parking/parking.core.json > "$tmp/out" 2> "$tmp/err" || {
    cat "$tmp/out" "$tmp/err" >&2; fail "tests after a parked task"; }
grep -F '4 of 4 tests and examples passed' "$tmp/out" "$tmp/err" > /dev/null || fail "not 4 tests after a parked task"

# cases/talk.core.json prints a line, reads a byte and prints its number, or
# `end` without one. The answers are those of the reference for each input.
talk=$here/cases/talk.core.json
talks() {
    want=$1; line=$2; text=$3; shift 3
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    printf "$text" > "$tmp/want"
    if [ "$status" != "$want" ] || ! cmp -s "$tmp/out" "$tmp/want" || [ "$(tail -1 "$tmp/err")" != "$line" ]; then
        cat "$tmp/out" "$tmp/err" >&2; fail "talk $*: status $status, or not: $line"; fi
}
from_file() { bounded 60 "$tmp/core-run" run $talk < "$1"; }
from_pipe() { printf B | bounded 60 "$tmp/core-run" run $talk; }
from_none() { bounded 60 "$tmp/core-run" run $talk <&-; }
printf A > "$tmp/one"
mkdir "$tmp/dir"
running=' Interpreter  running talk::main'
unread='error[K0507]: console I/O: read_byte: stdin read failed: Is a directory (os error 21)'
# A directory or a named pipe of the shell of Git for Windows is no such input
# for a Windows program.
if [ -n "$windows" ]; then echo "interp: a directory as the input and a caller that waits for a line were NOT RUN on Windows"
else
    talks 1 "$unread" 'first\n' from_file "$tmp/dir"
    talks 1 "$unread" 'first\n' from_file /
fi
# Any other failed read is no end of the input either. README.md says how it
# differs from the reference.
from_output() { bounded 60 "$tmp/core-run" run $talk 0> "$tmp/unread"; }
talks 101 'Makoto runtime check failed' 'first\n' from_output
talks 0 "$running" 'first\n65\n' from_file "$tmp/one"
talks 0 "$running" 'first\nend\n' from_file /dev/null
talks 0 "$running" 'first\n66\n' from_pipe
# A closed Windows handle fails the read. The POSIX host detects absent stdin.
if [ -n "$windows" ]; then talks 101 'Makoto runtime check failed' 'first\n' from_none
else talks 0 "$running" 'first\nend\n' from_none; fi
# A line reaches a caller that waits for it before it answers. The time limit
# is 600 waits of a second, so that a busy machine is not a failure.
if [ -z "$windows" ]; then
mkfifo "$tmp/in"
: > "$tmp/out"
(ulimit -t 60; exec "$tmp/core-run" run $talk) < "$tmp/in" > "$tmp/out" 2> "$tmp/err" & talker=$!
exec 9> "$tmp/in"
waits=0
while [ "$(cat "$tmp/out")" != first ] && [ $waits -lt 600 ]; do sleep 1; waits=$((waits+1)); done
said=$(cat "$tmp/out")
# What interrupts the wait for a byte does not end the read.
for turn in 1 2 3; do
    for signal in WINCH STOP CONT; do kill -s $signal $talker 2> /dev/null || :; done
    sleep 1
done
kill -0 $talker 2> /dev/null || fail "a talk that was interrupted"
printf C >&9
exec 9>&-
wait $talker || fail "a talk with its caller"
[ "$said" = first ] || fail "the first line came only after the answer"
printf 'first\n67\n' | cmp - "$tmp/out" || fail "another end of the talk"
fi

# An operation without a value is a fault: division by zero has status 103, and
# a result outside its type 102. The program of cases/undefined.txt reads a
# byte and evaluates the operation of that number. Any other byte is fine.
limited 60 "$tmp/core-cases" program $here/cases/undefined.txt 1 > "$tmp/undefined.json" || fail "the program of undefined.txt"
k=0
while [ $k -lt 47 ]; do
    case $k in 4 | 5) want=103; class=div_zero ;; 46) want=0; class= ;; *) want=102; class=overflow ;; esac
    printf "\\$(printf %03o $k)" > "$tmp/one"
    status=0
    "$tmp/core-run" run "$tmp/undefined.json" < "$tmp/one" > "$tmp/out" 2> "$tmp/err" || status=$?
    id=$(sed -n 's/^error\[K0501\]: the program faulted: `main::main#s[0-9]*\.\([a-z_]*\)\.[0-9]*`$/\1/p' "$tmp/err")
    [ "$status $id" = "$want $class" ] && [ ! -s "$tmp/out" ] || {
        cat "$tmp/out" "$tmp/err" >&2; fail "operation $k without a value: status $status"; }
    k=$((k+1))
done

# What `old` observes of a `&mut` buffer, when the postconditions name the entry
# values of some parameters only. cases/entry has a package, the Core that the
# reference makes of it, and its messages for `kamotsu test`. It fails the three
# examples whose quantifier has no bound.
stored=$here/cases/entry
gzip -dc $stored/core.json.gz > "$tmp/entry.json" || fail "the Core of cases/entry"
says() { # PROGRAM FORMAT ANSWER
    status=0
    limited 60 "$tmp/core-run" test "$1" --sources $stored --message-format "$2" > "$tmp/out" 2> "$tmp/err" || status=$?
    cat "$tmp/out" "$tmp/err" | cmp - "$stored/$3" && [ "$status" = 1 ] || fail "another answer than cases/entry/$3, or status $status"
}
says "$tmp/entry.json" human human.txt
says "$tmp/entry.json" json json.txt
# The same with != for == in every postcondition that reads an entry value. The
# reference refuses to run a program with an open goal, so broken.txt and
# broken.facts follow from its answers above: what was equal breaks the clause.
awk '{
    n = split($0,part,/{"origin":"SpecFile","prop":/)
    printf "%s", part[1]
    for (i = 2; i <= n; i++) {
        if (index(part[i],"{\"Old\":")) sub(/\["Eq",/,"[\"Ne\",",part[i])
        printf "{\"origin\":\"SpecFile\",\"prop\":%s", part[i]
    }
    print ""
}' "$tmp/entry.json" > "$tmp/broken.json"
says "$tmp/broken.json" json broken.txt
sed -n 's/^> //p' $stored/broken.facts > "$tmp/script"
limited 60 "$tmp/core-cases" facts "$tmp/broken.json" "$tmp/script" > "$tmp/facts" || fail "the facts of cases/entry"
grep -E '^(> |returned|fault|check|violation|nonconforming|resource|inconclusive)' "$tmp/facts" | cmp - $stored/broken.facts || fail "other facts than cases/entry/broken.facts"

# A specification function nests as deep as it has `let` lines, and the source
# does not limit them. cases/lets.core.json is what the reference compiler
# makes of `let a0 = x; a0` in a function that a postcondition compares with
# its argument. The reference also passes the test with 1,000 such lines, each
# of them the one before. A last value of 4 breaks the postcondition.
for lines in 1 1000 3000; do
    for last in "\"Bound\":$((lines-1))" '"Int":"4"'; do
        awk -v lines=$lines -v last="$last" '{
            at = index($0,"{\"kind\":{\"Let\":[{\"id\":0,"); s = substr($0,at)
            x = index(s,"{\"kind\":{\"Local\":0}"); y = index(s,"{\"kind\":{\"Bound\":0}"); z = index(s,"]},\"span\":")
            printf "%s", substr($0,1,at-1)
            for (i = 0; i < lines; i++) {
                t = substr(s,1,x-1); sub(/"id":0/,"\"id\":" i,t); printf "%s", t
                t = i == 0 ? substr(s,x,y-x) : substr(s,y,z-y) ","; sub(/"Bound":0/,"\"Bound\":" (i-1),t); printf "%s", t
            }
            t = substr(s,y,z-y); sub(/"Bound":0/,last,t); printf "%s", t
            e = substr(s,z); e = substr(e,1,index(e,",\"decreases\":")-1)
            for (i = 0; i < lines; i++) printf "%s", e
            print substr(s,z+length(e)) }' $here/cases/lets.core.json > "$tmp/lets.json"
        [ $lines != 1 ] || case $last in *Int*) ;; *) cmp "$tmp/lets.json" $here/cases/lets.core.json || fail "not the stored program" ;; esac
        status=0
        limited 60 "$tmp/core-run" test "$tmp/lets.json" > "$tmp/out" 2> "$tmp/err" || status=$?
        case $last in *Int*) want='1  = note: contract check `main::f#s0.postcondition.1` failed' ;; *) want='0 ' ;; esac
        [ "$status $(grep -h '= note: ' "$tmp/out" "$tmp/err" | sed 's/^ *//')" = "$(echo "$want" | sed 's/  */ /')" ] || {
            head -c 1000 "$tmp/out" "$tmp/err" >&2; fail "$lines lines of let that end in $last: status $status"; }
    done
done

# The command itself. `answers STATUS TEXT ARGUMENT...` states the exit status
# and a line of the error stream.
answers() {
    want=$1; line=$2; shift 2
    status=0
    limited 60 "$tmp/core-run" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != "$want" ] || ! grep -F -x -e "$line" "$tmp/err" > /dev/null; then
        cat "$tmp/out" "$tmp/err" >&2; fail "core-run $*: status $status, or not: $line"; fi
}
mask=$golden/mask.core.json
answers 2 'error[K0001]: --alloc-fail-at counts allocations from 1' run $mask --alloc-fail-at 0
answers 2 'error[K0001]: --sched-seed takes a non-negative integer, not `x`' test $mask --sched-seed x
# A number may have one plus sign.
answers 2 'error[K0001]: --alloc-fail-at counts allocations from 1' run $mask --alloc-fail-at +0
answers 2 'error[K0001]: choose one of --alloc-fail-at and --alloc-fail-seed' run $mask --alloc-fail-at +1 --alloc-fail-seed +2
for number in + ++1 +-1 -1 18446744073709551616; do
    answers 2 "error[K0001]: --sched-seed takes a non-negative integer, not \`$number\`" test $mask --sched-seed $number
done
answers 2 "core-run: not a Core program: $here/check.sh" run $here/check.sh
sed 's/"entry":[0-9]*/"entry":null/' $mask > "$tmp/bad.json"
answers 1 'error[K0507]: the program has no entry point' run "$tmp/bad.json"
sed 's/"entry":[0-9]*/"entry":0/' $mask > "$tmp/bad.json"
answers 1 'error[K0507]: the program is not well-formed Core (1 diagnostics)' run "$tmp/bad.json"
# Of more than five diagnostics the first five are listed.
several() {
    limited 60 "$tmp/core-run" run "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err" && fail "ran an ill-formed program"
    count=$(sed -n 's/^error\[K0507\]: the program is not well-formed Core (\([0-9]*\) diagnostics)$/\1/p' "$tmp/err")
    shown=$(grep -c '^  E09' "$tmp/err")
    [ -n "$count" ] && [ "$count" "$1" 5 ] && [ "$shown" = 5 ] || { cat "$tmp/err" >&2; fail "not five lines for $count diagnostics"; }
}
empty='"entry":null,"examples":[],"files":["src/main.mkt"],"fns":[],"lemmas":[],"package":"none","spec_fns":[],"types":[]}'
printf '{"consts":[],%s' "$empty" > "$tmp/bad.json"
several -eq
sed 's/"module":"main"/"module":""/g' $golden/search.core.json > "$tmp/bad.json"
several -gt
# The output of a program as it runs, and its exit status.
prints() {
    want=$1; place=$2; status=0
    limited 60 "$tmp/core-cases" program $here/cases/samples.txt "$place" > "$tmp/sample.json" || fail "program $place of samples.txt"
    limited 60 "$tmp/core-run" run "$tmp/sample.json" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" = "$want" ] && cmp "$tmp/want" "$tmp/out" || { cat "$tmp/err" >&2; fail "program $place of samples.txt: status $status"; }
}
printf '7\n-3\n255\n-5\n-3\n1\n16\n8\n2147483648\n-4\n200\n20\n9\n' > "$tmp/want"
prints 0 3
printf '1 10\n7 7\n0\n2\n3\n5 0\n-42\ta"b\\\000\377\n' > "$tmp/want"
prints 200 5
# A test run also reports the constants that violate their types.
limited 60 "$tmp/core-cases" program $here/cases/contracts.txt 17 > "$tmp/constants.json" || fail "program 17 of contracts.txt"
violates='error[K0507]: front end admitted a constant that violates its type: coerced value violates refinement'
for name in Small Pct; do answers 1 "$violates main::$name" test "$tmp/constants.json"; done
# Output that cannot be written is a failure.
status=0
if [ -n "$windows" ]; then limited 60 "$tmp/core-run" run "$tmp/sample.json" >&- 2> "$tmp/err" || status=$?
else (ulimit -t 60; exec "$tmp/core-run" run "$tmp/sample.json") < /dev/null >&- 2> "$tmp/err" || status=$?; fi
case $status in 0 | 200) fail "output without a destination gave status $status" ;; esac
# A report makes its directory and replaces an older one.
for turn in first second; do
    limited 60 "$tmp/core-run" test $mask --coverage-report "$tmp/reports/new/cov.info" > "$tmp/out" 2> "$tmp/err" || {
        cat "$tmp/out" "$tmp/err" >&2; fail "the $turn coverage report"; }
    test -f "$tmp/reports/new/cov.info" || fail "no $turn coverage report"
done
# Why a file cannot be written or read. Nothing that is there is changed.
echo text > "$tmp/plain"
ln -s plain "$tmp/link"
# Windows reports a missing path when a parent component is a regular file.
below_file='Not a directory (os error 20)'
if [ -n "$windows" ]; then below_file='No such file or directory (os error 2)'; fi
because() { answers 1 "error[K0002]: cannot write coverage report $1: $2" test $mask --coverage-report "$1"; }
because "$tmp/plain/cov.info" 'File exists (os error 17)'
because "$tmp/plain/below/cov.info" "$below_file"
because "$tmp/reports" 'expected a regular output file'
because "$tmp/link" 'expected a regular output file'
because "$tmp/plain/" 'expected a file name'
[ "$(cat "$tmp/link")" = text ] && [ -h "$tmp/link" ] || fail "a report replaced another file"
because() { answers 2 "error[K0001]: cannot read the world file $1: $2" run $mask --world "$1"; }
because "$tmp/none.json" 'No such file or directory (os error 2)'
because "$tmp/plain/world.json" "$below_file"
because "$tmp/reports" 'Is a directory (os error 21)'

# Coverage reports, against those of the reference for a package with a
# library below it, from the package itself and from two directories above.
stored=$here/cases/coverage
report() {
    want=$1; shift
    limited 60 "$tmp/core-run" test "$@" --coverage-report "$tmp/cov.info" > "$tmp/out" 2> "$tmp/err" || {
        cat "$tmp/out" "$tmp/err" >&2; fail "coverage of $*"; }
    cmp "$tmp/cov.info" "$want" || fail "another coverage report: $*"
}
app="$stored/app.core.json --sources $stored/app --sources $stored/lib"
own="--coverage-file src/main.mkt --coverage-file src/helper.mkt"
report $stored/app.info $app
report $stored/app.info $app --coverage-prefix '' $own
report $stored/nested.info $app --coverage-prefix sub/covapp/ $own
report $stored/lib.info $stored/lib.core.json --sources $stored/lib --coverage-file src/spare.mkt --coverage-file src/parity.mkt
report /dev/null $app --coverage-file src/none.mkt
answers 2 'core-run: --coverage-prefix and --coverage-file need --coverage-report' test $app $own
answers 2 'core-run: --coverage-prefix and --coverage-file need --coverage-report' run $app $own
answers 2 'core-run: no source text for --coverage-file src/parity.mkt' test $stored/app.core.json --sources $stored/app \
    --coverage-report "$tmp/cov.info" --coverage-file src/parity.mkt
answers 1 "error[K0002]: cannot write coverage report $tmp/cov.info: source path cannot be represented in LCOV" \
    test $app --coverage-report "$tmp/cov.info" --coverage-prefix 'a
b/'

# The whole entry point of examples/parallel-map, which maps 65,535 words. Each
# invariant speaks of the whole array, so the run does not evaluate contracts.
# The lines with a statement, and those reached by the tests and examples and
# by both runs, are those of the reference's own test. The entry point calls
# both mapping functions and no test.
parallel="$stored/parallel_map.core.json --sources examples/parallel-map --coverage-prefix examples/parallel-map/"
table() {
    awk -v main=" $1 " -v map=" $2 " '
        function file(name, lines, reached,    row, n, i, hit, hits) {
            print "SF:examples/parallel-map/src/" name
            n = split(lines,row," "); hits = 0
            for (i = 1; i <= n; i++) { hit = index(reached," " row[i] " ") > 0; hits += hit; print "DA:" row[i] "," hit }
            print "LF:" n; print "LH:" hits; print "end_of_record"
        }
        BEGIN {
            file("main.mkt","7 8 9 18 19 20 26 27 29 34 35 36 43 44 45",main)
            file("map.mkt","2 3 10 11 12 13 14 20 21 22 28 29 30",map)
        }'
}
table "18 19 20 26 27 29 34 35 36 43 44 45" "2 3 10 11 12 13 14 20 21 22 28 29 30" > "$tmp/suite.want"
table "7 8 9 18 19 20 26 27 29" "2 3 10 11 12 13 14" > "$tmp/entry.want"
table "7 8 9 18 19 20 26 27 29 34 35 36 43 44 45" "2 3 10 11 12 13 14 20 21 22 28 29 30" > "$tmp/both.want"
report "$tmp/suite.want" $parallel
grep -F '6 of 6 tests and examples passed' "$tmp/err" > /dev/null || { cat "$tmp/err" >&2; fail "tests of parallel-map"; }
mv "$tmp/cov.info" "$tmp/suite"
limited 60 "$tmp/core-run" run $parallel --skip-contracts --coverage-report "$tmp/entry" > "$tmp/out" 2> "$tmp/err" || {
    cat "$tmp/out" "$tmp/err" >&2; fail "the entry point of parallel-map"; }
[ ! -s "$tmp/out" ] || fail "parallel-map printed something"
cmp "$tmp/entry" "$tmp/entry.want" || fail "another coverage report of the entry point"
# A line counts if either run reached it.
awk 'NR == FNR { if (/^DA:.*,1$/) reached[FNR] = 1; next }
    /^SF:/ { hits = 0 }
    /^DA:/ { if (/,1$/) reached[FNR] = 1; hit = FNR in reached; hits += hit; sub(/,.*/,""); $0 = $0 "," hit }
    /^LH:/ { $0 = "LH:" hits }
    { print }' "$tmp/entry" "$tmp/suite" > "$tmp/both"
cmp "$tmp/both" "$tmp/both.want" || fail "another coverage report of both runs"
# Without the option a run does evaluate contracts. Here `main` promises 1 and
# returns 0, and its arrays have 3 elements.
sed 's/65535/3/g; s/{"Int":"0"},"span":{"file":0,"hi":71,"lo":70}/{"Int":"1"},"span":{"file":0,"hi":71,"lo":70}/' \
    $stored/parallel_map.core.json > "$tmp/bad.json"
status=0
limited 60 "$tmp/core-run" run "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err" || status=$?
[ "$status" = 1 ] || { cat "$tmp/err" >&2; fail "a broken contract gave status $status"; }
limited 60 "$tmp/core-run" run "$tmp/bad.json" --skip-contracts > "$tmp/out" 2> "$tmp/err" || {
    cat "$tmp/err" >&2; fail "--skip-contracts evaluated a contract"; }
answers 2 'core-run: unknown option --skip-contracts' test $mask --skip-contracts

# Why a test run did not end with status 0. In late.core.json one test recurses
# without end and one reads the clock, which only world.json has. The reference
# passes 2 of its 3 tests with that file and stops with status 3 without it.
late=$here/cases/reason/late.core.json
reason() {
    want=$1; text=$2; shift 2
    rm -f "$tmp/reason"
    status=0
    limited 60 "$tmp/core-run" test "$@" --reason "$tmp/reason" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" = "$want" ] || { cat "$tmp/out" "$tmp/err" >&2; fail "status $status, not $want: $*"; }
    if [ "$want" = 0 ]; then
        if [ -e "$tmp/reason" ]; then fail "a reason for status 0: $*"; fi
    else
        printf %s "$text" | cmp - "$tmp/reason" || fail "another reason: $*"
    fi
}
reason 1 '1 of 3 tests and examples failed' $late --world $here/cases/reason/world.json
reason 3 'incomplete interpreter run' $late
reason 0 '' $app
reason 1 "cannot write coverage report $tmp/cov.info: source path cannot be represented in LCOV" \
    $app --coverage-report "$tmp/cov.info" --coverage-prefix 'a
b/'
# A file that is already there stays as it is, and the status says so.
echo older > "$tmp/reason"
answers 3 "core-run: cannot write $tmp/reason" test $late --world $here/cases/reason/world.json --reason "$tmp/reason"
[ "$(cat "$tmp/reason")" = older ] || fail "--reason replaced a file"
answers 2 'core-run: unknown option --reason' run $late --reason "$tmp/reason"

# The record of the options, once or not at all.
record='{"alloc_fail":{"at":3},"kind":"interpreter-options","sched_seed":7,"schema":"makoto.kamotsu.message.v0","world":null}'
for mode in run test; do
    for told in '' --options-told; do
        limited 60 "$tmp/core-run" $mode $app --message-format json --sched-seed 7 --alloc-fail-at 3 $told > "$tmp/out" 2> "$tmp/err" || {
            cat "$tmp/out" "$tmp/err" >&2; fail "$mode $told"; }
        # The output of the program need not end with a line feed.
        count=$(grep -h -F -x -e "$record" "$tmp/out" "$tmp/err" | wc -l)
        other=$(grep -h interpreter-options "$tmp/out" "$tmp/err" | wc -l)
        if [ -z "$told" ]; then expected=1; else expected=0; fi
        [ "$count" -eq $expected ] && [ "$other" -eq $expected ] || fail "$mode $told: $count records of the options"
    done
done
echo "Core interpreter: every stored case and 8 stored programs"
