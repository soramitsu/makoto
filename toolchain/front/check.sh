#!/bin/sh
# Check the front end.
#   check.sh [COMPILER [PART ...]]    (default target/toolchain/makoto-seed)
# The parts are programs, makotoc, replay, tests, cases, noticed, packages,
# mutants and runs. All of them run by default. `programs` builds the case
# runner with its unit tests, `makotoc` the package program and `replay` the
# interpreter and the Core checker that `runs` needs. The other parts do not depend on each other.
# Set KEEP to a directory to keep the programs between runs, and OPTIMIZE for
# their C compiler flags.
#
# The cases*.txt files hold what the reference front end of revision 48cecfbf
# printed for each case: its diagnostics, or the digest of the Core program.
# cases_facts.txt holds the references and effects that its tests state, and
# cases_lapsed.txt the refusal of a use after a change (E0668), which is newer
# than that revision: its text and the names are those of lapsed_check and its
# test in crates/makoto-front. cases_graphs.txt has module graphs with and
# without cycles, and cases_aliases.txt random aliases of each other, with the
# errors in order. cases_tests.txt has the programs of the tests in
# crates/makoto-front that no other file has, named after them. Each answer
# has the outcome that its test asserts. `core *` stands where a standard
# module differs from that revision. cases_data.txt is tests/data_02.mkt, which
# is also changed by `mutants`. The form of the files is described in
# fr_test_main.mkt. packages.txt gives the number of sources and the
# digest that the same revision printed for packages of this repository.
# runs.txt holds what those tests assert about runs of accepted cases.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
here=toolchain/front
compiler=target/toolchain/makoto-seed
if [ "$#" -gt 0 ]; then compiler=$1; shift; fi
[ "$#" -gt 0 ] || set -- programs makotoc replay tests cases noticed packages mutants runs
tmp=$(mktemp -d "${TMPDIR:-/tmp}/front.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${KEEP:-$tmp/bin}
mkdir -p "$bin"
fail() { echo "front: $*" >&2; exit 1; }
modules() { dir=$1 head=$2; shift 2; for m do printf 'toolchain/%s/%s%s ' "$dir" "$head" "$m"; done; }

standard="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
shared="$(modules core '' wire declarations execution specs) $(modules image '' image core_ids core_types) toolchain/base/diag
$(modules syntax syn_ unicode codes ast lex check parse profile debug)
$(modules validate val_ print diag types spec flow profile body records graph items)
$(modules front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value pat spec \
    exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final intrinsics facts program)"

# The module names have no spaces.
# shellcheck disable=SC2046,SC2086
part_programs() {
    [ -x "$bin/front" ] || sh toolchain/build-tool.sh "$compiler" "$here/fr_test_main.mkt" "$bin/front" --tests "$bin/front-tests" \
        --std "$standard" -- $shared $(modules front fr_ review state_test big_test body_test init_test load_test exec_test intrinsics_test fnvalues_test spec_test)
}
# shellcheck disable=SC2046,SC2086
part_makotoc() {
    [ -x "$bin/makotoc" ] || sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$bin/makotoc" --host \
        --std "$standard binary64 float_shortest directory unicode git_tree" -- $shared $(modules front fr_ package strict) \
        $(modules certify cert_ text names value toml digest semver codes schema report manifest files sources policy lock number json inventory) \
        $(modules sources src_ toml object git strict lock index catalog graph solve fetch control) \
        $(modules commands cmd_ report lessons record replace graph generate needs) \
        $(modules recipe rc_ target archive) $(modules wasm wasm_ vec fault num module body fuel load exec run generator files)
}
# shellcheck disable=SC2046,SC2086
part_replay() {
    [ -x "$bin/core-cases" ] || sh toolchain/build-tool.sh "$compiler" toolchain/interp/cases.mkt "$bin/core-cases" --std "$standard" -- \
        $(modules core '' wire declarations execution specs) $(modules image '' image core_ids core_types) \
        $(modules validate val_ print diag types spec flow profile body records graph items) \
        $(modules interp int_ big heap types code eval sched body world state builtin exec run record report cover options show cases \
            candidate normal model contract admit facts operators tests)
    [ -x "$bin/core-check" ] || sh toolchain/build-tool.sh "$compiler" toolchain/validate/main.mkt "$bin/core-check" --std "$standard" -- \
        $(modules core '' wire declarations execution specs) $(modules image '' image core_ids core_types) \
        $(modules validate val_ print diag types spec flow profile body records graph items)
}
part_tests() { "$bin/front-tests" || fail "a unit test failed"; }
part_cases() {
    for cases in "$here"/cases*.txt; do
        "$bin/front" "$cases" || fail "$cases differs"
    done
    # The fields of an invariant are a second type of Core. Its name is not one
    # of the source, so no reference has it.
    awk '/^# / { on = $2 == "one-declaration-of-an-invariant"; $0 = $1 " " $2 " " $3 } on' "$here/cases_facts.txt" > "$tmp/one"
    "$bin/front" "$tmp/one" core > "$tmp/one.core" || fail "the case of an invariant has no program"
    sed 's/.*,"types":\[//' "$tmp/one.core" | grep -o '{"Struct":{\|{"Refine":{\|"name":{"module":"intervals","name":"[^"]*"}' > "$tmp/one.types" || fail "the program of an invariant has no types"
    printf '%s\n' '{"Struct":{' '"name":{"module":"intervals","name":"{fields#Range}"}' '{"Refine":{' '"name":{"module":"intervals","name":"Range"}' |
        cmp - "$tmp/one.types" || fail "an invariant has other types"
    # One array literal is too long to be stored.
    awk 'BEGIN {
        printf "# array-of-65536-elements 0.1\n== src/main.mkt\nfn main() { let a = ["
        for (i = 1; i < 65536; i++) printf "0u8, "
        printf "0u8]; }\n--\n{\"code\":\"E0403\",\"kind\":\"diagnostic\",\"labels\":[],\"location\":{\"column\":21,\"end_column\":327701,\"end_line\":1,"
        printf "\"file\":\"src/main.mkt\",\"line\":1},\"message\":\"an array literal of 65536 elements; arrays have at most 65535\","
        printf "\"notes\":[],\"schema\":\"makoto.kamotsu.message.v0\",\"severity\":\"error\"}\n"
    }' > "$tmp/long"
    "$bin/front" "$tmp/long" || fail "a long array literal differs"
    # 9000 aliases that each name the next one, and the same closed to a ring.
    awk -v n=9000 'BEGIN {
        for (ring = 0; ring < 2; ring++) {
            printf "# %d-aliases-%s 0.1\n== src/main.mkt\n", n, ring ? "in-a-ring" : "forward"
            for (i = 0; i < n; i++) printf "type T%d = T%d;\n", i, i + 1
            if (!ring) printf "type T%d = u8;\nfn f(x: T0) -> u8 { x }\nfn main() {}\n--\n", n
        }
        printf "type T%d = T0;\nfn main() {}\n--\n{\"code\":\"E0402\",\"kind\":\"diagnostic\",\"labels\":[{\"location\":{\"column\":1,\"end_column\":14,", n
        printf "\"end_line\":1,\"file\":\"src/main.mkt\",\"line\":1},\"text\":\"defined here\"}],\"location\":{\"column\":14,\"end_column\":16,"
        printf "\"end_line\":%d,\"file\":\"src/main.mkt\",\"line\":%d},\"message\":\"the definition of type `T0` depends on itself\",", n + 1, n + 1
        printf "\"notes\":[],\"schema\":\"makoto.kamotsu.message.v0\",\"severity\":\"error\"}\n"
    }' | sed '/^fn f(x: T0)/,/^--$/ { /^--$/ a\
core sha256:2888421f9921e83db3d65de06ed9f51aabf5a6d4d182e148a323d7076a1857e7
    }' > "$tmp/aliases"
    "$bin/front" "$tmp/aliases" || fail "a long chain of aliases differs"
    # A constant may wait for 7500 constants and expressions. The reference
    # overflows its stack here, so this refusal is not from it. Code that is
    # not optimized overflows before the limit, with 28 KB for each constant.
    awk -v n=4000 'BEGIN {
        printf "# %d-constants-forward 0.1\n== src/main.mkt\n", n
        for (i = 0; i < n; i++) printf "const C%d: u64 = 1 + C%d;\n", i, i + 1
        printf "const C%d: u64 = 1;\nfn main() {}\n--\n{\"code\":\"E0471\",\"kind\":\"diagnostic\",\"labels\":[],\"location\":{\"column\":20,\"end_column\":29,", n
        printf "\"end_line\":2501,\"file\":\"src/main.mkt\",\"line\":2501},\"message\":\"the constants needed here are nested deeper than 7500 constants and expressions (an implementation limit)\","
        printf "\"notes\":[],\"schema\":\"makoto.kamotsu.message.v0\",\"severity\":\"error\"}\n"
    }' > "$tmp/constants"
    if [ "${OPTIMIZE:-}" = -O0 ]; then
        echo "front: the limit of nested constants is not checked with -O0"
    else
        "$bin/front" "$tmp/constants" || fail "a long chain of constants differs"
    fi
    # Each public function of the acceptance packages has a contract in a
    # specification file.
    awk '/^# / { $0 = $0 " review some" } /^core sha256:/ { $0 = "traits none\nno undeclared" } { print }' "$here/cases_packages.txt" > "$tmp/review"
    "$bin/front" "$tmp/review" || fail "a public function has no contract in a specification file"
    # The pattern of the first loop does not notice a file that is gone.
    absent=
    for name in cases cases_aliases cases_consts cases_data cases_exec cases_facts cases_fnvalues cases_graphs cases_items \
        cases_lapsed cases_modules cases_order cases_packages cases_recursion cases_review cases_spec cases_tests; do
        [ -s "$here/$name.txt" ] || absent="$absent $name.txt"
    done
    [ -z "$absent" ] || fail "missing:$absent"
}

# A changed expectation, a changed digest and a damaged file are noticed.
refused() { # NAME FILE
    if "$bin/front" "$2" > "$tmp/out" 2>&1; then fail "missed $1"; fi
}
part_noticed() {
    # shellcheck disable=SC2016
    sed 's/duplicate variant `A`/duplicate variant `B`/' "$here/cases.txt" > "$tmp/changed"
    refused "a changed diagnostic" "$tmp/changed"
    [ "$(grep -c 'but found' "$tmp/out")" = 1 ] || fail "a changed diagnostic did not fail its own case alone"
    awk '/^core sha256:/ && !done { $0 = "core sha256:" sprintf("%064d", 0); done = 1 } { print }' "$here/cases_exec.txt" > "$tmp/digest"
    refused "a changed digest" "$tmp/digest"
    [ "$(grep -c 'but found' "$tmp/out")" = 1 ] || fail "a changed digest did not fail its own case alone"
    sed 1d "$here/cases.txt" > "$tmp/damaged"
    refused "a damaged case file" "$tmp/damaged"
    echo "front: 3 damaged files noticed"
}

# packages.txt: PACKAGE SOURCES sha256:DIGEST. The packages use no standard module, so
# only the contracts of the built-in functions are given.
part_packages() {
    mkdir "$tmp/std"
    cp std/intrinsics.spec.mkt "$tmp/std/"
    n=0
    while read -r package sources digest; do
        "$bin/makotoc" emit-core --std "$tmp/std" "$package" > "$tmp/core.json" 2> "$tmp/log" || { cat "$tmp/log" >&2; fail "$package is refused"; }
        grep -qF "($sources source files; Core $digest)" "$tmp/log" || { cat "$tmp/log" >&2; fail "$package has other sources or another Core program"; }
        n=$((n+1))
    done < "$here/packages.txt"
    # A package with an error prints its diagnostic and no program.
    mkdir -p "$tmp/bad/src"
    printf '[package]\nname = "a"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.1.0"\n' > "$tmp/bad/Kamotsu.toml"
    echo 'fn main() { let x: u8 = true; }' > "$tmp/bad/src/main.mkt"
    if "$bin/makotoc" emit-core --std "$tmp/std" "$tmp/bad" > "$tmp/core.json" 2> "$tmp/log"; then fail "accepted a package with a type error"; fi
    [ ! -s "$tmp/core.json" ] || fail "printed a program for a refused package"
    grep -q 'E0500' "$tmp/log" || fail "a type error has another diagnostic"
    # The manifest grants no effect.
    echo 'fn main() uses io { print_bool(true); }' > "$tmp/bad/src/main.mkt"
    if "$bin/makotoc" emit-core --std "$tmp/std" "$tmp/bad" > "$tmp/core.json" 2> "$tmp/log"; then fail "accepted an effect without its capability"; fi
    # shellcheck disable=SC2016
    grep -qF '`main::main` uses `io`, which the package'"'"'s `[capabilities]` do not grant' "$tmp/log" || fail "an effect without its capability has another diagnostic"
    echo "front: $n packages have the stored Core digest"
}

# Every line of these packages deleted or doubled, and every replacement of
# the Rust robustness test at revision ffcb95ce7.
part_mutants() {
    for cases in packages data; do
        "$bin/front" "$here/cases_$cases.txt" mutants > "$tmp/out" || { cat "$tmp/out" >&2; fail "a change to a package of cases_$cases.txt"; }
        tail -n 1 "$tmp/out"
    done
}

# runs.txt: requests to toolchain/interp/cases.mkt, with `case NAME` for a
# stored case in the place of its program. A line `change TEXT` and a line
# `to TEXT` after it damage the Core first, as a test does before it calls the
# validator. A change to the same text only asks that the text is there.
part_runs() {
    streaming=language_tests/constants::streaming_bytes_reuse_the_live_workspace_budget_between_calls.1
    reading=language_tests/runtime::input_retries_interruption_and_propagates_read_errors_before_the_call_returns.1
    { awk '/^case / { print $2 }' "$here/runs.txt"; echo $reading; } > "$tmp/names"
    awk 'NR == FNR { wanted[$1] = 1; next } /^# / { on = $2 in wanted } on' "$tmp/names" "$here"/cases*.txt > "$tmp/wanted"
    "$bin/front" "$tmp/wanted" core > "$tmp/cores" || fail "a case of runs.txt has no program"
    LC_ALL=C awk 'FNR == 1 { file++ }
        file == 1 && /^# / { name = $2; after = 0; next }
        file == 1 && /^--$/ { after = 1; next }
        file == 1 { if (after && !/^\{"code":/) core[name] = $0; next }
        /^case / { program = core[$2]; if (program == "") { print "case " $2 " has no program"; exit } ready = 1; next }
        /^change / { old = substr($0, 8); next }
        /^to / { at = index(program, old); if (!at) { print "nothing to change"; exit }
            program = substr(program, 1, at - 1) substr($0, 4) substr(program, at + length(old)); next }
        /^> / && ready { print "program " program; ready = 0 }
        { print }' "$tmp/cores" "$here/runs.txt" > "$tmp/replay"
    "$bin/core-cases" check "$tmp/replay" || fail "a run differs from runs.txt"
    # Two tests give their program bytes to read, and the runner passes on its
    # own input. A run that needs too much workspace takes none of it.
    given() { # NAME INPUT OUTPUT, the requests on standard input
        { awk -v name="$1" '/^# / { on = $2 == name } on && /^\{"consts":/ { print "program " $0 }' "$tmp/cores"; cat; } > "$tmp/asked"
        # The two texts are formats with octal escapes.
        # shellcheck disable=SC2059
        printf "$2" | "$bin/core-cases" check "$tmp/asked" > "$tmp/out" || { cat "$tmp/out" >&2; fail "another run of $1"; }
        asked=$(grep -c '^> ' "$tmp/asked")
        # shellcheck disable=SC2059
        { printf "$3"; echo "$asked of $asked requests answered as stored"; } | cmp - "$tmp/out" || fail "another output of $1"
    }
    given $streaming '\000\377' '0\n255\nend' <<'END'
> set input on
> set workspace 3
> entry
resource limit: more than 3 live scratch bytes
> set workspace 4
> entry
exit 255
no failed
no undefined
no unknown
no violation
END
    given $reading '\377' '' <<'END'
> set input on
> entry
exit 255
no failed
no undefined
no unknown
no violation
END
    # Two of those tests also assert that profile 0.1 refuses their program.
    for name in src-tests_02-collections-686 tests_02/boxed_examples::closed_boxes_supply_fresh_owners_for_arguments_and_outcomes.1; do
        awk -v name="$name" '/^# / { on = $2 == name } on && /^\{"consts":/' "$tmp/cores" > "$tmp/core.json"
        [ -s "$tmp/core.json" ] || fail "$name has no program"
        if "$bin/core-check" profile "$tmp/core.json" > "$tmp/out" 2>&1; then fail "profile 0.1 accepts $name"; fi
        grep -q 'E0928.*not supported in 0\.1' "$tmp/out" || { cat "$tmp/out" >&2; fail "another refusal of $name"; }
    done
}

for part do
    case "$part" in
        programs|makotoc|replay|tests|cases|noticed|packages|mutants|runs) "part_$part" ;;
        *) fail "no part $part" ;;
    esac
done
