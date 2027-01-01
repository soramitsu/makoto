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
#   native     programs that Clang builds and this machine runs
# recorded/reports.tar.gz and recorded/refusals.txt have the answers of kamotsu
# at revision 48cecfbf to `learn --compare` with `--selection native` for the
# package tests/tune, with the same given times. tests/label and tests/warm are
# packages that `learn --out` of that revision wrote, and the recorded reports
# are those of the candidate that it selected. The texts of the refinements are
# those of `learn --compare --prove-refinement`. The revision had another text of runner.c,
# so the digest of the caller is masked in the reports, and only the part of a
# C text before the runner is compared. The names of the architecture and the
# system are masked too. The member `output_sources` belongs to the command
# around the report.
set -eu
if [ "$#" -lt 3 ]; then echo "usage: check.sh TOOLS MAKOTOC STANDARD [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=$(CDPATH='' cd "$1" && pwd -P)
makotoc=$2
standard=$3
shift 3
if [ "$#" = 0 ]; then set -- units runner reports refusals tables rows native; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-benchmark.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C TMPDIR="$tmp"
passed=0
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
        "$tools/main" "$@" > "$tmp/out" 2>&1 || code=$?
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

native() {
    clock 'fake_clock(t)' > "$tmp/clock.c"
    code=0
    "$tools/cases" clock "$tmp/clock.c" > "$tmp/out" 2>&1 || code=$?
    [ "$code" = 0 ] || fail "the clock is refused"
    has '"repeats": 4,'
    clock '((t)->tv_sec = (t)->tv_nsec = 0)' > "$tmp/clock.c"
    code=0
    "$tools/cases" clock "$tmp/clock.c" > "$tmp/out" 2>&1 || code=$?
    [ "$code" = 1 ] || fail "a clock that stands still is accepted"
    has 'native timer did not advance at the batch limit'

    # Each side has its own expected results.
    accepts time values - $m::first $m::fast 2 $m::lists $m::signed $m::zero -
    has '"speedup": '
    refuses 'candidate disagrees with interpreter at benchmark row 1' time values - $m::first $m::fast 2 $m::lists $m::signed $m::signed -

    # Wide words and big integers, one series for each row.
    wide="$m::most $m::all $m::least $m::half"
    accepts each values - $m::words $m::words 1 "$wide" $m::sum $m::sum -
    has '"measurement": "mean-of-input-medians",'
    for wrong in low_differs high_differs; do
        refuses 'candidate disagrees with interpreter at benchmark row 0' each values - $m::words $m::words 1 "$wide" $m::sum $m::$wrong -
    done
    tracking calloc > "$tmp/calloc.c"
    accepts each values - $m::less $m::less 2 $m::small_edge $m::below_edge $m::below_edge - "$tmp/calloc.c"
    [ "$(grep -c '"repeats": ' "$tmp/out")" = 2 ] || fail "not one series for each row"
    good
    refuses 'candidate disagrees with interpreter at benchmark row 1' each values - $m::less $m::less 2 $m::small_edge $m::below_edge $m::below_wrong - "$tmp/calloc.c"
    has 'exit status: 3'
    accepts each values - $m::more $m::more 2 $m::large_edge $m::above_edge $m::above_edge - "$tmp/calloc.c"
    refuses 'candidate disagrees with interpreter at benchmark row 1' each values - $m::more $m::more 2 $m::large_edge $m::above_edge $m::above_wrong - "$tmp/calloc.c"
    has 'exit status: 3'

    # Vector results are compared by their live bytes and released.
    accepts time values - $m::bytes $m::bytes 2 $m::seven $m::made $m::made -
    refuses 'teacher disagrees with interpreter at benchmark row 1' time values - $m::bytes $m::bytes 2 $m::seven $m::unmade $m::made -
    tracking realloc > "$tmp/realloc.c"
    accepts time values - $m::rows $m::rows 2 $m::seven $m::good_rows $m::good_rows - "$tmp/realloc.c"
    refuses 'candidate disagrees with interpreter at benchmark row 1' time values - $m::rows $m::rows 2 $m::seven $m::good_rows $m::bad_rows - "$tmp/realloc.c"
    has 'exit status: 3'
    refuses 'teacher disagrees with interpreter at benchmark row 1' time values - $m::rows $m::rows 2 $m::failing $m::no_rows $m::no_rows - "$tmp/realloc.c"
    has 'exit status: 3'

    # A change of state starts from fresh inputs, in one program and with
    # separate libraries, and every result and every state is compared.
    inputs='step::empty step::goes step::slots'
    for kind in state abi; do
        accepts $kind step step step::apply step::apply 2 "$inputs" step::event - 'step::saved - step::moved'
        if [ $kind = abi ]; then has '"measurement": "external-abi",'; has '"rows": 2,'; [ "$(grep -c '"candidate_loaded_first": ' "$tmp/out")" = 4 ] || fail "not three runs"; good; fi
        words='disagrees with interpreter at benchmark row 1'
        refuses "$words" $kind step step step::apply step::apply 2 "$inputs" step::wrong_event - 'step::saved - step::moved'
        refuses "$words" $kind step step step::apply step::apply 2 "$inputs" step::event - 'step::wrong_saved - step::moved'
        refuses "$words" $kind step step step::apply step::apply 2 "$inputs" step::event - 'step::saved - step::slots'
    done
    refuses 'post-state for argument 2' state step step step::apply step::apply 2 "$inputs" step::event - 'step::saved - -'
}

for group in "$@"; do
    case $group in
        units|runner|reports|refusals|tables|rows|native) "$group" ;;
        *) echo "check.sh: no group $group" >&2; exit 2 ;;
    esac
    echo "$group passed"
done
echo "Native benchmarks: $passed checks passed"
