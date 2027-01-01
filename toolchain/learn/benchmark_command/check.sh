#!/bin/sh
# Check the native benchmarks of `kamotsu learn`.
#   check.sh TOOLS MAKOTOC STANDARD [GROUP ...]
# TOOLS is a directory that build.sh made, MAKOTOC the front end of
# toolchain/front and STANDARD the directory of the standard library.
#   units      the tests of the modules
#   runner     lbench_runner.mkt has the text of runner.c
#   reports    whole reports, C texts and commands with a compiler that prints
#              given times, against recorded answers
#   refusals   what is refused before a program runs, and how a program may end
#   tables     the C text of chosen values
#   rows       the values and final states that a file of rows leads to
#   series     programs that Clang builds and this machine runs: every series has
#              all of its pairs, every time is positive, each side has its own
#              expected results, and the clock may stop or jump
#   wide       the same with wide words and big integers, one series for each row
#   changes    the same with arguments that a call changes, in one program and
#              with separate libraries
#   native     the same with vectors
# The last four also change a report, a clock or the C text of a program, and
# the same check must then fail.
# recorded/reports.tar.gz and recorded/refusals.txt have the answers of kamotsu
# at revision 48cecfbf to `learn --compare` with `--selection native` for the
# package tests/tune, with the same given times. tests/label and tests/warm are
# packages that `learn --out` of that revision wrote, and the recorded reports
# are those of the candidate that it selected. The texts of the refinements are
# those of `learn --compare --prove-refinement`. The revision had another text
# of runner.c, so the digest of the caller is masked in the reports, and only
# the part of a C text before the runner is compared. The names of the
# architecture and the system are masked too. The member `output_sources`
# belongs to the command around the report.
set -eu
if [ "$#" -lt 3 ]; then echo "usage: check.sh TOOLS MAKOTOC STANDARD [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=$(CDPATH='' cd "$1" && pwd -P)
makotoc=$2
standard=$3
shift 3
if [ "$#" = 0 ]; then set -- units runner reports refusals tables rows series wide changes native; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-benchmark.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C TMPDIR="$tmp"
passed=0
tool=main
fail() { echo "check.sh: $1" >&2; if [ -s "$tmp/out" ]; then tail -n 5 "$tmp/out" | cut -c 1-600 >&2; fi; exit 1; }
good() { passed=$((passed+1)); }

core() { # NAME [PACKAGE]
    if [ -s "$tmp/$1.json" ]; then return; fi
    "$makotoc" emit-core --std "$standard" "${2:-$here/tests/$1}" > "$tmp/$1.json" 2> "$tmp/log" || { cat "$tmp/log" >&2; fail "$1 is refused"; }
}

# ---- Given times ------------------------------------------------------------

# A program gets the libraries of the teacher and of the candidate and whether
# the candidate is loaded first.
print_times() {
    echo '#!/bin/sh'
    case $1 in
        once) echo 'echo "1 21 0 0"; i=0; while [ $i -lt 16 ]; do echo "$((1000+i*7)) $((900+i*3))"; i=$((i+1)); done' ;;
        plain) echo 'echo "64 21 0 0"; i=0; while [ $i -lt 16 ]; do echo "$((1000+i*7)) $((900+i*3))"; i=$((i+1)); done' ;;
        tie) echo 'echo "32 21 0 0"
n=$(cksum < "$2"); n=${n%% *}; a=$((n % 7)); b=$(($(cksum < "$1" | cut -d" " -f1) % 5))
i=0; while [ $i -lt 16 ]; do echo "$((1000000+i*70+b)) $((900000+i*30+a*$3+a))"; i=$((i+1)); done' ;;
        pick) echo 'echo "32 21 0 0"
n=$(cksum < "$2"); n=${n%% *}; a=$((n % 5)); b=$(($(cksum < "$1" | cut -d" " -f1) % 5))
i=0; while [ $i -lt 16 ]; do echo "$((1000000+i*70+b)) $((900000+i*30-a*1500+$3))"; i=$((i+1)); done' ;;
        best) echo 'echo "32 21 0 0"
n=$(cksum < "$2"); n=${n%% *}; a=$((n % 5)); b=$(($(cksum < "$1" | cut -d" " -f1) % 5))
i=0; while [ $i -lt 16 ]; do echo "$((1000000+i*70+b)) $((900000+i*30-a*15000+$3))"; i=$((i+1)); done' ;;
        each) echo 'n=$(sed -n "s/^#define LEARN_ROWS //p" bench.c); k=0
while [ $k -lt $n ]; do
    echo "$((1 << (k % 5))) 21 0 0"
    i=0; while [ $i -lt 16 ]; do echo "$((5000+k*137+i*7)) $((900+k*11+i*3))"; i=$((i+1)); done
    echo; k=$((k+1))
done' ;;
        huge) echo 'echo "1 21 0 0"; i=0; while [ $i -lt 16 ]; do echo "18446744073709551$((600+i)) $((i%3+1))"; i=$((i+1)); done' ;;
        zero) echo 'echo "64 21 0 0"; i=0; while [ $i -lt 16 ]; do echo "$((1000+i*7)) $((i-9 > 0 ? 0 : 5))"; i=$((i+1)); done' ;;
        odd) echo 'echo "3 21 0 0"' ;;
        fail) echo 'echo "  row mismatch  " >&2; exit 3' ;;
        killed) echo 'kill -9 $$' ;;
    esac
}

# Run the tool with the stand-in for Clang. The answer is in $tmp/out.
measure() { # TIMES WORDS ...
    mkdir -p "$tmp/bin"
    cp "$here/tests/clang" "$tmp/bin/clang"
    chmod +x "$tmp/bin/clang"
    rm -rf "$tmp/capture"
    mkdir "$tmp/capture"
    print_times "$1" > "$tmp/times"
    shift
    code=0
    env LEARN_CAPTURE="$tmp/capture" LEARN_TIMES="$tmp/times" PATH="$tmp/bin:/usr/bin:/bin" \
        "$tools/$tool" "$@" > "$tmp/out" 2>&1 || code=$?
}

tune() { # TIMES INPUTS [TIES]
    given=$1
    shift
    measure "$given" tune "$tmp/tune.json" step::apply step::quick step "$@"
}

# The architecture and the system are those of one machine.
masked() {
    sed 's/\("caller_digest": \)"sha256:[0-9a-f]*"/\1"caller"/; s/"arch": "[a-z0-9_]*"/"arch": "ARCH"/; s/"os": "[a-z]*"/"os": "OS"/' "$1"
}

commands() { for directory in "$tmp/capture"/*/; do echo "$(basename "$directory"): $(tr '\n' ' ' < "$directory/args")"; done | sort -n; }

# What follows the library or its header, without the runner.
table_of() {
    size=$(($(wc -c < "$1")-$(wc -c < "$here/runner.c")))
    tail -c +$((size+1)) "$1" | cmp -s - "$here/runner.c" || fail "a caller ends with another runner"
    head -c "$size" "$1" | awk '
        { line[NR] = $0 }
        /^#include <stdlib.h>$/ { start = NR }
        END { for (i = start; i <= NR; i++) print line[i] }'
}

reports() {
    core tune
    mkdir "$tmp/want"
    gzip -dc "$here/recorded/reports.tar.gz" | tar -xf - -C "$tmp/want"
    # plain has equal libraries, tie near ones and best one that is faster. In
    # pick some libraries have the same bytes. huge has large and small times.
    for case in plain tie huge pick best; do
        want=$tmp/want/$case
        if [ "$case" = pick ]; then LEARN_SAME=1; export LEARN_SAME; fi
        case $case in
            tie|pick|best) tune "$case" "$tmp/want/rows.json" "$tmp/want/ties.json" ;;
            *) tune "$case" "$tmp/want/rows.json" ;;
        esac
        unset LEARN_SAME
        [ "$code" = 0 ] || fail "$case ended with $code"
        masked "$tmp/out" > "$tmp/got"
        # The commands and the artifacts of the libraries differ on Linux.
        if [ "$(uname -s)" = Darwin ]; then cmp "$want/latency.json" "$tmp/got" || fail "$case has another report"; good; fi
        for file in "$tmp/capture"/*/caller.c; do
            number=$(basename "$(dirname "$file")")
            table_of "$file" > "$tmp/table"
            cmp "$want/table-$number.c" "$tmp/table" || fail "$case has another caller"
            good
        done
        if [ "$(uname -s)" = Darwin ]; then
            commands > "$tmp/commands"
            cmp "$want/commands" "$tmp/commands" || fail "$case has other commands"
            good
        fi
    done
    # Functions without state, learned by the same revision. `warm` has one
    # series for each row.
    for case in label warm; do
        core $case
        want=$tmp/want/$case
        if [ $case = label ]; then measure plain time "$tmp/label.json" step::label step::fast "$want/rows.json"
        else measure each each "$tmp/warm.json" x::y x::y_learned "$want/rows.json"; fi
        [ "$code" = 0 ] || fail "$case ended with $code"
        masked "$tmp/out" > "$tmp/got"
        cmp "$want/report.json" "$tmp/got" || fail "$case has another report"
        table_of "$tmp/capture/0/bench.c" > "$tmp/table"
        cmp "$want/table-0.c" "$tmp/table" || fail "$case has another program"
        commands > "$tmp/commands"
        cmp "$want/commands" "$tmp/commands" || fail "$case has another command"
        passed=$((passed+3))
    done
    # Each side has its own results and final states.
    core retrieval "$here/../../../examples/learn-refinement"
    want=$tmp/want/refine
    measure plain refine "$tmp/retrieval.json" lookup::original lookup::indexed lookup "$want/rows.json"
    table_of "$tmp/out" > "$tmp/table"
    cmp "$want/result.c" "$tmp/table" || fail "a refinement has another text"
    measure plain refine "$tmp/tune.json" step::apply step::quick step "$tmp/want/rows.json"
    table_of "$tmp/out" > "$tmp/table"
    cmp "$want/state.c" "$tmp/table" || fail "a refinement with state has another text"
    passed=$((passed+2))
}

refusals() {
    core tune
    mkdir -p "$tmp/rows"
    printf '%s\n' '[[0,0,0,0,1,2],[0,0,0,1,1,2],[1,7,9,1,255,255]]' > "$tmp/plain.json"
    given=plain
    while IFS= read -r line; do
        text=${line#*: }
        case "$line" in
            'times: '*) given=$text; cp "$tmp/plain.json" "$tmp/rows.json" ;;
            'rows: '*) given=plain; printf '%s' "$text" > "$tmp/rows.json" ;;
            'many: '*) given=plain
                { printf '['; i=1; while [ "$i" -lt "${text%% *}" ]; do printf '%s,' "${text#* }"; i=$((i+1)); done; printf '%s]' "${text#* }"; } > "$tmp/rows.json" ;;
            'says: '*)
                if [ "$given" = clang ]; then LEARN_CLANG_FAIL=1; export LEARN_CLANG_FAIL; given=plain; fi
                tune "$given" "$tmp/rows.json"
                unset LEARN_CLANG_FAIL
                printf 'says: %s\n' "$text" > "$tmp/expected"
                [ "$code" = 1 ] && cmp -s "$tmp/expected" "$tmp/out" || { cat "$tmp/expected" >&2; fail "another answer (exit $code)"; }
                good ;;
            'passes: '*)
                tune "$given" "$tmp/rows.json"
                [ "$code" = 0 ] && grep -qF "\"rows\": $text," "$tmp/out" || fail "refused rows that are good"
                good ;;
            '#'*|'') ;;
            *) fail "unknown line $line" ;;
        esac
    done < "$here/recorded/refusals.txt"
    tune plain "$tmp/absent.json"
    printf 'says: cannot read %s: No such file or directory (os error 2)\n' "$tmp/absent.json" > "$tmp/expected"
    cmp -s "$tmp/expected" "$tmp/out" || fail "another answer for a file that is absent"
    good
}

# ---- Chosen values ----------------------------------------------------------

chosen() { # KIND PACKAGE MODULES F G ROWS ARGS TEACHER CANDIDATE AFTER [LAST]
    kind=$1
    package=$2
    shift 2
    core "$package"
    code=0
    "$tools/cases" "$kind" "$tmp/$package.json" "$@" > "$tmp/out" 2>&1 || code=$?
}

accepts() { chosen "$@"; [ "$code" = 0 ] || fail "$2 is refused with $code"; good; }
refuses() { # WORDS KIND PACKAGE ...
    words=$1
    shift
    chosen "$@"
    [ "$code" = 1 ] && grep -qF -- "$words" "$tmp/out" || fail "expected the refusal: $words"
    good
}
has() { grep -qF -- "$1" "$tmp/out" || fail "the answer has no $1"; good; }

units() { "$tools/tests" || fail "a test failed"; good; }

runner() {
    sh "$here/runner.sh" > "$tmp/runner.mkt"
    cmp "$tmp/runner.mkt" "$here/lbench_runner.mkt" || fail "lbench_runner.mkt is not runner.c"
    good
}

m=main
tables() {
    # An empty vector has a backing store, and a box points at its value.
    accepts table values - $m::annotate $m::annotate 1 "$m::nothing $m::leaf" $m::absent $m::two -
    has '[1] = {0};'
    has 'UINT64_C(128),NULL'
    has '&learn_box'
    has '{1,UINT64_C(2)}'
    if grep -q annotate "$tmp/out"; then fail "a table names a function"; fi
    good
    accepts table values - $m::annotate $m::annotate 1 "$m::lowest $m::leaf" $m::absent $m::two -
    refuses capacity table values - $m::annotate $m::annotate 1 "$m::lowest $m::leaf" $m::absent $m::two - short
    refuses 'out of range' table values - $m::words $m::words 1 "$m::most $m::too_large $m::least $m::half" $m::sum $m::sum - retype1
    refuses 'does not match native benchmark type' table values - $m::more $m::more 1 $m::negative $m::above_edge $m::above_edge -
    # The same value with the type of the parameter fails on its sign alone.
    accepts table values - $m::more $m::more 1 $m::too_large $m::above_edge $m::above_edge - retype0
    refuses 'does not match native benchmark type' table values - $m::more $m::more 1 $m::negative $m::above_edge $m::above_edge - retype0
}

# Rows of a file. The recorded messages of the refusals are in the group
# `refusals`; this package has the other conditions.
rows() {
    core state
    first='[[true,1,-128,127,"18446744073709551615",9,255],[0,false,0,0,17,9,255]]'
    values() { # FUNCTION FUNCTION ROWS
        printf '%s' "$3" > "$tmp/rows.json"
        code=0
        "$tools/cases" rows "$tmp/state.json" - "$m::$1" "$m::$2" "$tmp/rows.json" > "$tmp/out" 2>&1 || code=$?
    }
    values step step "$first"
    [ "$code" = 0 ] || fail "good rows are refused"
    cat > "$tmp/expected" <<'END'
args 0: {true, some [-128, 127]} 18446744073709551615 [9, 255]
result 0: 18446744073709551615
after 0: {false, some [-128, 127]} - [9, 0]
args 1: {false, none} 17 [9, 255]
result 1: 17
after 1: {true, none} - [9, 0]
END
    cmp "$tmp/expected" "$tmp/out" || fail "other values"
    good
    refused() { [ "$code" = 1 ] && grep -qF -- "$1" "$tmp/out" || fail "expected the refusal: $1"; good; }
    values step bad "$first"; refused 'interpreter transitions differ on row 0'
    values broken broken '[[1]]'; refused 'main::broken on row 0: failed, unknown or incomplete interpreter checks'
    values broken broken '[[0]]'; [ "$code" = 0 ] || fail "a promise that holds is refused"; good
    values stops stops '[[0]]'; refused 'main::stops on row 0: did not return normally'
    # An endless run stops at the limit of the interpreter, with these words of
    # the first implementation.
    values spins spins '[[1,3],[7,100000000]]'
    refused 'main::spins on row 1: did not return normally (ResourceLimit(Steps(10000000)))'
    values no_mut no_mut '[[1]]'; refused 'state benchmark needs at least one mutable argument'
    values step no_mut '[[1]]'; refused 'learning needs matching parameter'
    for words in '[]' '[[]]' '[[2,0,0,0,17,9,255]]' '[[1,0,-1,0,17,9,255]]' '[[1,1,128,0,17,9,255]]' '[[1,1,0,0,1.5,9,255]]' \
        '[[1,1,0,0,18446744073709551616,9,255]]' '[[1,1,0,0,17,9,255,0]]'; do values step step "$words"; refused '--inputs'; done
    values wide wide '[[1]]'; refused 'exceeds the fixture storage or nesting limit'
    values vast vast '[[1]]'; refused 'exceeds the fixture storage or nesting limit'
    values deep deep '[[1]]'; refused 'exceeds the fixture storage or nesting limit'
}

# ---- Programs of this machine -----------------------------------------------

# What the report in $tmp/out says. Every member and every element has a line of
# its own. Each check is one awk program, because a busy machine starts new
# processes slowly.
report=$tmp/out
says() { # AWK_PROGRAM [VARIABLE=VALUE ...], with `name` and `value` of a member
    program=$1
    shift
    awk "$@" '
        { deep = match($0,/[^ ]/)-1; name = ""; value = substr($0,deep+1) }
        /^ *"[a-z0-9_]*": / { name = $1; gsub(/[":]/,"",name); value = substr($0,index($0,": ")+2) }
        { sub(/,$/,"",value) }
        function above(x) { return x ~ /^[0-9]+(\.[0-9]+)?(e-?[0-9][0-9]?)?$/ && x+0 > 0 }
        '"$program" "$report"
}

is() { # MEMBER VALUE
    says 'deep == 2 && name == key { n++; good = value == wanted } END { exit !(n == 1 && good) }' -v key="$1" -v wanted="$2"
}
more() { # MEMBER NUMBER
    says 'deep == 2 && name == key { n++; good = above(value) && value+0 > least+0 } END { exit !(n == 1 && good) }' -v key="$1" -v least="$2"
}

# The array has this many elements.
listed() { # MEMBER COUNT
    says 'deep == 2 { inside = name == key && value == "["; found += inside; next }
        inside && deep == 4 && value !~ /^[\]}]/ { n++ }
        END { exit !(found == 1 && n == wanted+0) }' -v key="$1" -v wanted="$2"
}

# The three times of the whole report are finite numbers above zero.
positive() {
    says 'deep == 2 && name ~ /^(teacher_ns|candidate_ns|speedup)$/ { n++; if (!above(value)) bad = 1 } END { exit !(n == 3 && !bad) }'
}

# Each series of the report, also those of its runs, has 16 pairs of whole
# numbers above zero.
timed() { # NUMBER_OF_SERIES
    says 'name == "paired_batch_ns" { if (value != "[") bad = 1; edge = deep; inside = 1; text = ""; next }
        inside && deep > edge { text = text substr($0,deep+1); next }
        inside {
            inside = 0
            n = gsub(/\[[1-9][0-9]*,[1-9][0-9]*\]/,"P",text)
            if (n != 16 || text !~ /^P(,P)*$/) bad = 1
            series++
        }
        END { exit !(series == wanted+0 && !bad && !inside) }' -v wanted="$1"
}

# A report with one series for each row has no pairs, but these times and the
# repetitions of every row. All of them are above zero.
rows_timed() { # ROWS
    says 'deep == 6 && name != "" { if (name ~ /^(candidate_ns|repeats|speedup|teacher_ns)$/ && above(value)) n++; else bad = 1 }
        END { exit !(n == 4*wanted && !bad) }' -v wanted="$1"
}

must() { "$@" || fail "the report fails: $*"; good; }
# The same check has to fail when this sed program has changed the report.
unless() { # SED_PROGRAM CHECK ...
    sed "$1" "$tmp/out" > "$tmp/changed"
    if cmp -s "$tmp/out" "$tmp/changed"; then fail "nothing to change with $1"; fi
    shift
    report=$tmp/changed
    if "$@"; then fail "a changed report passes: $*"; fi
    report=$tmp/out
    good
}

# The series of a report and what makes the same check fail: a pair less, and
# a time of zero.
paired() { # NUMBER_OF_SERIES
    must timed "$1"
    unless '/"paired_batch_ns": \[$/{n;N;N;N;d;}' timed "$1"
    unless '/"paired_batch_ns": \[$/{n;n;s/[0-9][0-9]*/0/;}' timed "$1"
}

durations() {
    must positive
    unless 's/^  "teacher_ns": [^,]*/  "teacher_ns": 0.0/' positive
    unless 's/^  "candidate_ns": [^,]*/  "candidate_ns": null/' positive
    unless 's/^  "speedup": [^,]*/  "speedup": -1.0/' positive
}

# Chosen values, but a sed program changes the C text of the measured program.
altered() { # SED_PROGRAM WORDS KIND PACKAGE ...
    LEARN_ALTER=$1
    words=$2
    shift 2
    LEARN_ALTERED=$tmp/altered
    LEARN_CLANG=$(command -v clang) || fail "no clang"
    export LEARN_ALTER LEARN_ALTERED LEARN_CLANG
    mkdir -p "$tmp/alter"
    cp "$here/tests/alter" "$tmp/alter/clang"
    chmod +x "$tmp/alter/clang"
    rm -f "$tmp/altered"
    kept=$PATH
    PATH=$tmp/alter:$PATH
    chosen "$@"
    PATH=$kept
    [ -s "$tmp/altered" ] || fail "no C text was changed with $LEARN_ALTER"
    [ "$code" = 1 ] && grep -qF -- "$words" "$tmp/out" || fail "expected of a changed program: $words"
    good
}

# The first pair takes a millisecond, then the clock is fast. A zero comes
# partway through the measurement with two repetitions.
clock() { # EXPRESSION
    cat <<'END'
#include <time.h>
#define LEARN_ROWS 1
#define LEARN_CALL_LIMIT 262144
#define LEARN_PAIRS 16
#define LEARN_WARMUPS 4
static int learn_inputs[1], learn_results[1], learn_expected[2][1];
#define LEARN_TEACHER(i) learn_inputs[i]
#define LEARN_CANDIDATE(i) learn_inputs[i]
#define learn_equal(a,b) ((a) == (b))
static int fake_clock(struct timespec *t) {
    static int calls;
    static long now;
    int pair = calls++ / 4;
    if (pair != 4 + LEARN_WARMUPS + 2) now += (pair == 1 ? 1 : 1000000);
    t->tv_sec = 0;
    t->tv_nsec = now;
    return 0;
}
END
    echo "#define clock_gettime(id,t) $1"
    cat "$here/runner.c"
}

# Count the live results of a library. The program stops with a signal when
# one is lost or released twice, also after a wrong result.
tracking() { # ALLOCATOR
    cat <<'END'
#include <stdlib.h>
static size_t outstanding, allocations;
END
    if [ "$1" = calloc ]; then cat <<'END'
static void *track_calloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    if (p && ++outstanding != 1) abort();
    ++allocations;
    return p;
}
END
    else cat <<'END'
static void *track_realloc(void *p, size_t n) {
    int fresh = p == NULL;
    void *q = realloc(p, n);
    if (fresh && q) {
        ++allocations;
        if (++outstanding > 2) abort();
    }
    return q;
}
END
    fi
    cat <<'END'
static void track_free(void *p) {
    if (p && !outstanding--) abort();
    free(p);
}
__attribute__((destructor)) static void verify_frees(void) {
    if (outstanding || !allocations) abort();
}
END
    echo "#define $1 track_$1"
    echo '#define free track_free'
}

# The report of a program with its own clock.
ticks() { # [SED_PROGRAM]
    clock 'fake_clock(t)' > "$tmp/whole.c"
    sed "${1:-}" "$tmp/whole.c" > "$tmp/clock.c"
    if [ $# != 0 ] && cmp -s "$tmp/whole.c" "$tmp/clock.c"; then fail "no clock to change with $1"; fi
    code=0
    "$tools/cases" clock "$tmp/clock.c" > "$tmp/out" 2>&1 || code=$?
}

series() {
    # A jump during the calibration and a zero partway through the measurement
    # with two repetitions lead to four.
    ticks
    [ "$code" = 0 ] || fail "the clock is refused"
    must is repeats 4
    must listed paired_batch_ns 16
    unless '/"paired_batch_ns": \[$/{n;N;N;N;d;}' listed paired_batch_ns 16
    paired 1
    durations
    # Without the jump, or without the zero, two repetitions are enough.
    for change in 's/pair == 1 ? 1 : 1000000/1000000/' 's/if (pair != 4 + LEARN_WARMUPS + 2) now/now/'; do
        ticks "$change"
        [ "$code" = 0 ] || fail "a plain clock is refused"
        if is repeats 4; then fail "four repetitions without a reason"; fi
        must is repeats 2
    done
    # A series of 15 pairs, and one that keeps the zero.
    ticks 's/^#define LEARN_PAIRS 16/#define LEARN_PAIRS 15/'
    [ "$code" = 1 ] || fail "15 pairs are accepted"
    has 'invalid native benchmark result'
    ticks 's/^ *if (!ns\[count\]\[0\] .*break;$//'
    [ "$code" = 1 ] || fail "a time of zero is accepted"
    has 'native timer did not advance'
    ticks 's/^#define clock_gettime(id,t) .*/#define clock_gettime(id,t) ((t)->tv_sec = (t)->tv_nsec = 0)/'
    [ "$code" = 1 ] || fail "a clock that stands still is accepted"
    has 'native timer did not advance at the batch limit'

    # Each side has its own expected results.
    accepts time values - $m::first $m::fast 2 $m::lists $m::signed $m::zero -
    must listed paired_batch_ns 16
    paired 1
    durations
    refuses 'candidate disagrees with interpreter at benchmark row 1' time values - $m::first $m::fast 2 $m::lists $m::signed $m::signed -
    refuses 'teacher disagrees with interpreter at benchmark row 1' time values - $m::first $m::fast 2 $m::lists $m::zero $m::zero -
    altered 's/(unsigned long long)ns\[i\]\[1\]/0ull/' 'native timer did not advance' \
        time values - $m::first $m::fast 2 $m::lists $m::signed $m::zero -
}

wide() {
    given="$m::most $m::all $m::least $m::half"
    accepts each values - $m::words $m::words 1 "$given" $m::sum $m::sum -
    must is measurement '"mean-of-input-medians"'
    must listed per_input 1
    must rows_timed 1
    durations
    for wrong in low_differs high_differs; do
        refuses 'candidate disagrees with interpreter at benchmark row 0' each values - $m::words $m::words 1 "$given" $m::sum $m::$wrong -
    done
    refuses 'out of range' table values - $m::words $m::words 1 "$m::most $m::too_large $m::least $m::half" $m::sum $m::sum - retype1

    # Exactly one live result at a time, and none at the end.
    tracking calloc > "$tmp/calloc.c"
    for side in 'less small_edge below_edge below_wrong' 'more large_edge above_edge above_wrong'; do
        # shellcheck disable=SC2086
        set -- $side
        accepts each values - $m::$1 $m::$1 2 $m::$2 $m::$3 $m::$3 - "$tmp/calloc.c"
        must listed per_input 2
        must rows_timed 2
        unless '/^  "per_input": \[$/{n;N;N;N;N;N;d;}' listed per_input 2
        unless '/^  "per_input": \[$/{n;n;s/: .*,/: 0.0,/;}' rows_timed 2
        durations
        refuses 'candidate disagrees with interpreter at benchmark row 1' each values - $m::$1 $m::$1 2 $m::$2 $m::$3 $m::$4 - "$tmp/calloc.c"
        has 'exit status: 3'
        # A program that forgets its results is stopped by the count, in the
        # measurement and after a wrong result.
        altered 's/^#define free track_free$/#define free(p) ((void)(p))/' 'signal: 6' \
            each values - $m::$1 $m::$1 2 $m::$2 $m::$3 $m::$3 - "$tmp/calloc.c"
        altered '/row %zu/,/exit(3)/s/LEARN_RELEASE();//' 'signal: 6' \
            each values - $m::$1 $m::$1 2 $m::$2 $m::$3 $m::$4 - "$tmp/calloc.c"
    done
    altered 's/learn_index < LEARN_ROWS; /learn_index < 1; /' 'invalid per-input native benchmark result' \
        each values - $m::more $m::more 2 $m::large_edge $m::above_edge $m::above_edge -
    refuses 'does not match native benchmark type' table values - $m::more $m::more 1 $m::negative $m::above_edge $m::above_edge - retype0
}

changes() {
    inputs='step::empty step::goes step::slots'
    apply() { # CHECK KIND RESULT FINAL_STATES, where CHECK has the words of a refusal
        words=$1
        kind=$2
        result=$3
        shift 3
        if [ -z "$words" ]; then accepts "$kind" step step step::apply step::apply 2 "$inputs" "step::$result" - "$1"
        else refuses "$words" "$kind" step step step::apply step::apply 2 "$inputs" "step::$result" - "$1"; fi
    }
    after='step::saved - step::moved'
    differs='disagrees with interpreter at benchmark row 1'
    apply '' state event "$after"
    must is rows 2
    paired 1
    durations
    apply '' abi event "$after"
    must is measurement '"external-abi"'
    must is rows 2
    must listed runs 3
    must more calls_per_batch 2
    unless 's/^  "calls_per_batch": [0-9]*/  "calls_per_batch": 2/' more calls_per_batch 2
    unless '/^  "runs": \[$/,/^    },$/{/^  "runs"/!d;}' listed runs 3
    # The series of the middle run is repeated at the top.
    paired 4
    durations
    for kind in state abi; do
        apply "$differs" $kind wrong_event "$after"
        apply "$differs" $kind event 'step::wrong_saved - step::moved'
        apply "$differs" $kind event 'step::saved - step::slots'
    done
    apply 'post-state for argument 2' state event 'step::saved - -'
    # A second call that starts from the state after the first one.
    altered 's/^#define LEARN_RESET() \(.*\)$/#define LEARN_RESET() do { static int once; if (!once++) \1; } while (0)/' "$differs" \
        state step step step::apply step::apply 2 "$inputs" step::event - "$after"
    altered 's/memcpy(learn_inputs + r .*;$/{ static size_t filled; if (r >= filled) { & filled = r+1; } }/' "$differs" \
        abi step step step::apply step::apply 2 "$inputs" step::event - "$after"
    # One repetition is accepted, but it is not a batch of several.
    core step
    tool=cases
    measure once abi "$tmp/step.json" step step::apply step::apply 2 "$inputs" step::event - "$after"
    tool=main
    [ "$code" = 0 ] || fail "the given times are refused"
    must is calls_per_batch 2
    if more calls_per_batch 2; then fail "one repetition passes"; fi
    good
}

native() {
    # Vector results are compared by their live bytes and released.
    accepts time values - $m::bytes $m::bytes 2 $m::seven $m::made $m::made -
    refuses 'teacher disagrees with interpreter at benchmark row 1' time values - $m::bytes $m::bytes 2 $m::seven $m::unmade $m::made -
    tracking realloc > "$tmp/realloc.c"
    accepts time values - $m::rows $m::rows 2 $m::seven $m::good_rows $m::good_rows - "$tmp/realloc.c"
    refuses 'candidate disagrees with interpreter at benchmark row 1' time values - $m::rows $m::rows 2 $m::seven $m::good_rows $m::bad_rows - "$tmp/realloc.c"
    has 'exit status: 3'
    refuses 'teacher disagrees with interpreter at benchmark row 1' time values - $m::rows $m::rows 2 $m::failing $m::no_rows $m::no_rows - "$tmp/realloc.c"
    has 'exit status: 3'
}

for group in "$@"; do
    case $group in
        units|runner|reports|refusals|tables|rows|series|wide|changes|native) "$group" ;;
        *) echo "check.sh: no group $group" >&2; exit 2 ;;
    esac
    echo "$group passed"
done
echo "Native benchmarks: $passed checks passed"
