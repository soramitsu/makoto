#!/bin/sh
# Check the obligation generator.
#   check.sh COMPILER [PART ...]
# The parts are programs, goldens, stored, contracts, closed, rules, cases, pins, refused,
# tools, support, report and lean. All of them run by default. Set KEEP to a directory to keep the
# programs between runs, and OPTIMIZE for their C compiler flags. Without the pinned Lean 4.30.0
# the part lean is skipped, and fails if it was asked for by name.
#
# golden/NAME holds the definitions, goals and digests of cases/NAME.core.
# They come from crates/ukehi/tests/golden. stored.txt gives digests for the
# eight programs in crates/makoto-core/tests/golden.
set -eu
compiler=${1:?usage: check.sh COMPILER [PART ...]}
shift
named=1
[ "$#" -gt 0 ] || { named=; set -- programs goldens stored contracts closed rules cases pins refused tools support report lean; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
here=$root/toolchain/obligations
cores=$root/crates/makoto-core/tests/golden
tmp=$(mktemp -d "${TMPDIR:-/tmp}/obligations.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${KEEP:-$tmp/bin}
mkdir -p "$bin"
fail() { echo "obligations: $*" >&2; exit 1; }
sha256_of() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -d ' ' -f 1; }
# tagged KIND FILE: the digest that names a definitions file or the prelude
tagged() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } > "$tmp/tagged"; sha256_of "$tmp/tagged"; }

shared="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/validate/val_print"
generator="ob_term ob_class ob_names ob_world ob_render ob_spec ob_linked ob_defs ob_state ob_wd ob_same ob_host ob_init ob_place ob_call ob_exec ob_profile ob_ledger ob_items ob_goals ob_report"
# A program with contract cases or models runs before its goals are made.
interpreter="big body builtin cases code contract eval exec heap model normal run sched state types world"
support="ob_scripts ob_closed ob_case ob_datatypes ob_bodies ob_copy ob_alpha ob_schemas ob_unfold ob_big ob_equations ob_induction ob_ground ob_interval ob_footprint ob_context ob_range"
proofs="toolchain/nativeproof/np_map toolchain/nativeproof/np_term toolchain/nativeproof/np_goal toolchain/nativeproof/np_num"
standard="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
program() {
    name=$1 main=$2
    shift 2
    [ -x "$bin/$name" ] || (cd "$root" && sh toolchain/build-tool.sh "$compiler" "$main" "$bin/$name" --tests "$bin/$name-tests" --std "$standard" -- "$@")
}
modules() { for m do printf 'toolchain/obligations/%s ' "$m"; done; }
runner() { modules ob_contract ob_closed; printf 'toolchain/nativeproof/np_map '; for m in $interpreter; do printf 'toolchain/interp/int_%s ' "$m"; done; }

# shellcheck disable=SC2046
part_programs() {
    program core-obligations toolchain/obligations/main.mkt $shared $(modules $generator) $(runner)
    program assemble toolchain/obligations/assemble.mkt $shared toolchain/validate/val_asm
    program cases toolchain/obligations/cases.mkt $shared toolchain/validate/val_asm $(modules ob_case $generator) $(runner)
}

# The operations that transform goals, proof scripts and closed tests.
# shellcheck disable=SC2046
part_tools() {
    program steps toolchain/obligations/steps.mkt $shared toolchain/validate/val_asm $proofs $(modules $generator $support)
}
part_support() {
    "$bin/steps-tests" || fail "a test in a module failed"
    "$bin/steps" "$here/cases/steps.cases" || fail "steps.cases failed"
}

part_goldens() {
    n=0
    for core in "$here"/cases/*.core; do
        name=$(basename "$core" .core)
        "$bin/assemble" "$core" > "$tmp/core.json" || fail "$name does not assemble"
        "$bin/core-obligations" --definitions "$tmp/core.json" > "$tmp/Defs.lean" || fail "$name: definitions"
        "$bin/core-obligations" --goals "$tmp/core.json" > "$tmp/Goals.lean" || fail "$name: goals"
        "$bin/core-obligations" --digests "$tmp/core.json" > "$tmp/goals.txt" || fail "$name: digests"
        for f in Defs.lean Goals.lean goals.txt; do
            cmp "$here/golden/$name/$f" "$tmp/$f" || fail "$name/$f differs"
        done
        n=$((n+1))
    done
    [ "$n" = 16 ] || fail "$n golden programs instead of 16"
    # The source names of generated names, and the first goal.
    "$bin/assemble" "$here/cases/aggregates.core" > "$tmp/core.json"
    "$bin/core-obligations" --names "$tmp/core.json" > "$tmp/names" || fail "the names of aggregates"
    source_name MakotoPkg.m_main.T_Point.f_x main::Point.x
    source_name MakotoPkg.m_main.T_Color.v_Blue main::Color::Blue
    grep -q '"goals":\[{"binders":\[{"name":"x0_p",[^]]*],"hypotheses":\[[^]]*],"id":"main::bump#s1.overflow.1","lean":"MakotoPkg.Goals.G1","number":1}' "$tmp/names" || fail "the names of the first goal"
    if "$bin/core-obligations" --explain=main::nope#s0.bounds.1 "$tmp/core.json" > "$tmp/out" 2> "$tmp/err"; then fail "an unknown obligation is explained"; fi
    [ ! -s "$tmp/out" ] && grep -q 'no obligation has this identity' "$tmp/err" || fail "another answer for an unknown obligation"
    # Instances, tuples and views have names that the notation of the programs cannot spell.
    cat > "$tmp/instances.core" <<'END'
(package names)
(struct main::INST (n u8))
(enum prelude::RESULT (Ok u64) (Err u8))
(struct prelude::TUPLE (0 u8) (1 u64))
(spec main::VIEW ((s main::INST)) u8 (is (field s 0 u8)))
(fn main::f ((a prelude::RESULT) (b prelude::TUPLE) (c main::INST)) () (do (assert (== (main::VIEW c) 3u8)) (return)))
END
    "$bin/assemble" "$tmp/instances.core" > "$tmp/plain" || fail "the program with instances does not assemble"
    sed -e 's/"name":"TUPLE"},/"name":"(u8,u64)"},"origin":"Tuple",/' -e 's/"name":"RESULT"},/"name":"Result<u64,u8>"},"origin":"Instance",/' \
        -e 's/"name":"INST"},/"name":"S<u8>"},"origin":"Instance",/' -e 's/"name":"VIEW"/"name":"main::S<u8>::view"/' "$tmp/plain" > "$tmp/core.json"
    "$bin/core-obligations" --rules=2 --names "$tmp/core.json" > "$tmp/names" || fail "the names of instances"
    source_name MakotoPkg.m_prelude.T_0526573756c743c7536342c75383e.v_Ok 'prelude::Result<u64,u8>::Ok'
    source_name MakotoPkg.m_prelude.T_02875382c75363429.f_0 'prelude::(u8,u64).0'
    source_name MakotoPkg.m_main.sf_06d61696e3a3a533c75383e3a3a76696577 'main::main::S<u8>::view'
    echo "obligations: 16 golden programs are identical, and 5 generated names have their source names"
}
source_name() { grep -qF "{\"lean\":\"$1\",\"source\":\"$2\"}" "$tmp/names" || fail "$1 is not the name of $2"; }

# stored.txt: NAME DEFINITIONS-DIGEST GOALS SHA256-OF-THE-DIGEST-LIST, with the digests
# that the reference compiler lists for the same Core digest. A goal digest covers the
# statement, the definitions, the prelude and the rule set.
part_stored() {
    while read -r name definitions goals list; do
        "$bin/core-obligations" --digests "$cores/$name.core.json" > "$tmp/goals.txt" || fail "$name is refused"
        "$bin/core-obligations" --definitions "$cores/$name.core.json" > "$tmp/Defs.lean"
        [ "$(tagged definitions "$tmp/Defs.lean")" = "$definitions" ] || fail "$name: definitions differ"
        [ "$(grep -c '^G' "$tmp/goals.txt" || :)" = "$goals" ] || fail "$name: number of goals differs"
        [ "$(sha256_of "$tmp/goals.txt")" = "$list" ] || fail "$name: digests differ"
        echo "obligations: $name has its $goals goals"
    done < "$here/stored.txt"
}

# Programs with contract cases and models. contracts/NAME.txt is the list of the
# reference. A contract that does not hold is refused with the reference's words.
part_contracts() {
    total=0
    for core in "$here"/contracts/*.core.json; do
        name=$(basename "$core" .core.json)
        "$bin/core-obligations" --rules=2 --digests "$core" > "$tmp/digests" || fail "$name is refused"
        grep '^G' "$tmp/digests" | cmp - "$here/contracts/$name.txt" || fail "$name: the goals differ"
        total=$((total+$(grep -c . "$here/contracts/$name.txt")))
        if "$bin/core-obligations" --rules=1 --digests "$core" > "$tmp/out" 2> "$tmp/err"; then fail "$name is accepted under rules 1"; fi
        [ ! -s "$tmp/out" ] || fail "$name: part of a list"
        # The encoding is checked before the contracts, so an enum with payloads is
        # what stops the two packages that have one.
        case "$name" in
            wide) first='error[U0002]: Ukehi cannot encode this Core: enum `window::Move`: payloads or a synthetic enum: not supported by rules version 1' ;;
            widecases) first='error[U0002]: Ukehi cannot encode this Core: enum `window::Mode`: payloads or a synthetic enum: not supported by rules version 1' ;;
            *) first='error[U0009]: contract cases and models require rules 2' ;;
        esac
        [ "$(head -1 "$tmp/err")" = "$first" ] || fail "$name: another refusal under rules 1"
    done
    [ "$total" = 101 ] || fail "$total goals with contracts instead of 101"
    wrong=0
    while IFS='|' read -r name from to text; do
        sed "s/$from/$to/" "$here/contracts/$name.core.json" > "$tmp/core.json"
        if cmp -s "$tmp/core.json" "$here/contracts/$name.core.json"; then fail "$name: $from changes nothing"; fi
        if "$bin/core-obligations" --rules=2 --digests "$tmp/core.json" > "$tmp/out" 2> "$tmp/err"; then fail "$name with $to is accepted"; fi
        [ ! -s "$tmp/out" ] || fail "$name with $to: part of a list"
        grep -qF "U0009" "$tmp/err" && grep -qF "$text" "$tmp/err" || { cat "$tmp/err" >&2; fail "$name with $to: another refusal"; }
        wrong=$((wrong+1))
    done <<'LIST'
finite|(3) => (7)|(3) => (8)|contract case 2 of window::sample does not match the computed result and mutable outputs
finite|(3) => (7)|(2) => (7)|contract case 2 of window::sample repeats an input tuple
finite|(3) => (7)|(256) => (7)|contract case 2 of window::sample could not be evaluated within the permitted types and limits
finite|(3) => (7)|(-1) => (7)|contract case 2 of window::sample could not be evaluated within the permitted types and limits
finite|(3) => (7)|(03) => (7)|contract case 2 of window::sample has a malformed or noncanonical input tuple
finite|(3) => (7)|(3) => (7,0)|contract case 2 of window::sample does not match the computed result and mutable outputs
finitearray|\[1;2\]|[1,1]|contract case 1 of window::read has a malformed or noncanonical input tuple
finitearray|\[1;2\]|[1;0]|contract case 1 of window::read has a malformed or noncanonical input tuple
finitearray|\[1;2\]|[1;1]|contract case 1 of window::read has a malformed or noncanonical input tuple
finitearray|\[1;2\]|[1;3]|contract case 1 of window::read could not be evaluated within the permitted types and limits
finitearray|\[1;2\]|[1;999999999999999999999]|contract case 1 of window::read has a malformed or noncanonical input tuple
finitearray|\[1;2\]|[1;65536]|contract case 1 of window::read has a malformed or noncanonical input tuple
models|sha256:0cb98310fab0eb6167cedf3520f857b267403e994fbe7a16495dba832c1640c7|sha256:0000000000000000000000000000000000000000000000000000000000000000|contract model mismatch for window::apply: expected sha256:0000000000000000000000000000000000000000000000000000000000000000, computed sha256:0cb98310fab0eb6167cedf3520f857b267403e994fbe7a16495dba832c1640c7
models|{"Int":{"ty":"U8","value":"1"}}|{"Int":{"ty":"U8","value":"2"}}|contract model mismatch for window::apply: expected sha256:0cb98310fab0eb6167cedf3520f857b267403e994fbe7a16495dba832c1640c7, computed sha256:770862df55dd683efacf2ced2270834cfd1cd3124b6cf167d89b7b1b6f704fdc
LIST
    echo "obligations: $total goals with contracts are identical and $wrong wrong contracts are refused"
}

# The goals of closed tests in the texts for a reader. closed_goals has what the
# reference wrote for a test that fails, and for a goal of another kind.
part_closed() {
    own=$here/closed_goals
    run() { "$bin/core-obligations" --rules=2 --closed-tests --sources="$own" "$1" "$own/core.json" > "$tmp/text" || fail "closed tests: $1"; cmp "$own/$2" "$tmp/text" || fail "closed tests: $1 differs"; }
    run --report="$own/verdicts" report.json
    run '--request=window::check_sample#s2.assert.1' request.json
    run '--explain=window::check_sample#s2.assert.1' closed.txt
    run '--explain=window::step#s2.overflow.1' whole.txt
    "$bin/core-obligations" --rules=2 '--explain=window::check_sample#s2.assert.1' "$own/core.json" > "$tmp/text" || fail "the ordinary goal"
    if grep -q 'closed-test' "$tmp/text"; then fail "a closed-test goal that was not asked for"; fi
    if "$bin/core-obligations" --closed-tests --digests "$own/core.json" > "$tmp/text" 2>/dev/null; then fail "closed tests under rules 1"; fi
    echo "obligations: the report, the request and the explanations of closed tests are identical"
}

# A program of the first language edition has the same goals under rules 2.
# Only their digests change, because a digest names the rule set.
part_rules() {
    for core in "$here"/cases/*.core "$cores"/*.core.json; do
        case "$core" in
            *.core) "$bin/assemble" "$core" > "$tmp/core.json" ;;
            *) cp "$core" "$tmp/core.json" ;;
        esac
        for rules in 1 2; do
            "$bin/core-obligations" --rules=$rules --archive "$tmp/core.json" > "$tmp/archive$rules" || fail "$core: rules $rules"
            "$bin/core-obligations" --rules=$rules --digests "$tmp/core.json" > "$tmp/digests$rules"
        done
        cmp "$tmp/archive1" "$tmp/archive2" || fail "$core: the goals depend on the rule set"
        for rules in 1 2; do sed 's/ sha256:[0-9a-f]\{64\}//' "$tmp/digests$rules" > "$tmp/ids$rules"; done
        cmp "$tmp/ids1" "$tmp/ids2" || fail "$core: the obligations depend on the rule set"
        grep '^G' "$tmp/digests1" > "$tmp/g1" || continue
        grep '^G' "$tmp/digests2" > "$tmp/g2"
        ! grep -qxF -f "$tmp/g1" "$tmp/g2" || fail "$core: a digest does not name the rule set"
    done
    echo "obligations: rules 1 and 2 agree on every program of the first edition"
}

part_cases() {
    "$bin/core-obligations-tests" || fail "a test in a module failed"
    "$bin/cases-tests" || fail "a test of the case runner failed"
    for f in "$here"/cases/rules?.cases; do "$bin/cases" "$f" || fail "$(basename "$f") failed"; done
}

# The stored Norito program is the pinned source with two more examples in sha2, the
# third and the fourth. Without them the archive has to be the pinned one.
part_pins() {
    want=$(sed -n 's/.*cat(&mut out,b"\([0-9a-f]\{64\}\)").*/\1/p' "$here/ob_goals.mkt")
    [ "$(tagged prelude "$root/formal/lean/Makoto/Prelude.lean")" = "$want" ] || fail "the pinned prelude digest is stale"
    "$bin/core-obligations" --definitions "$cores/norito.core.json" > "$tmp/Defs.lean"
    [ "$(sha256_of "$tmp/Defs.lean")" = 6e9d53c01d6d85d41fc01834bb5a5c752784ba2ef9ee2ba154c4f70ca084dce2 ] || fail "the Norito definitions differ"
    "$bin/core-obligations" --archive "$cores/norito.core.json" > "$tmp/norito"
    LC_ALL=C tr '\000\n' '\n\001' < "$tmp/norito" | LC_ALL=C awk '
        NR > 1 && NR % 2 == 0 {
            skip = 0
            if ($0 ~ /^sha2::@example[0-9]+#/) {
                n = substr($0, 15) + 0
                if (n == 3 || n == 4) skip = 1
                if (n > 4) $0 = "sha2::@example" (n-2) substr($0, index($0, "#"))
            }
        }
        !skip' | LC_ALL=C tr '\n\001' '\000\n' > "$tmp/pinned"
    [ "$(sha256_of "$tmp/pinned")" = 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c ] || fail "the Norito archive differs"
    echo "obligations: the prelude, the Norito definitions and all 2,804 pinned Norito statements match their pins"
}

# A refused program prints nothing on standard output.
part_refused() {
    printf '%s\n' '(package p) (fn main::f ((a-b u8)) () (requires (> (lift a-b) 0)) (do (assert true) (return)))' > "$tmp/bad.core"
    "$bin/assemble" "$tmp/bad.core" > "$tmp/bad.json"
    for form in --json --digests --archive --goals --definitions --ledger; do
        if "$bin/core-obligations" $form "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then fail "a name outside the alphabet is accepted"; fi
        [ ! -s "$tmp/out" ] || fail "$form prints part of a refused list"
        grep -q 'U0001' "$tmp/err" || fail "$form does not name the refusal"
        grep -q 'main::f' "$tmp/err" || fail "$form does not name the item"
    done
    echo "obligations: refusals print no part of a list"
}

# Explanations, requests and the proof report of a program with an assumption. report/ holds
# what the commands explain, prove --export and prove --report of the reference wrote for it,
# without the lines about its lock and with one line for each document.
part_report() {
    in=$here/report n=0
    describe() { "$bin/core-obligations" --rules=1 --sources="$in" "$1" "$in/core.json" > "$tmp/text" || fail "report: $1"; }
    for f in "$in"/explain.*.txt; do
        id=${f##*/explain.}
        describe "--explain=main::${id%.txt}"
        cmp "$f" "$tmp/text" || fail "report: the explanation of $id differs"
        n=$((n+1))
    done
    for f in "$in"/request.*.json; do
        id=${f##*/request.}
        describe "--request=main::${id%.json}"
        cmp "$f" "$tmp/text" || fail "report: the request for $id differs"
        n=$((n+1))
    done
    describe "--report=$in/proved.txt"
    cmp "$in/proved.json" "$tmp/text" || fail "report: the proof report differs"
    [ "$n" = 5 ] || fail "report: $n documents instead of 5"
    # Without the sources a place is an offset.
    "$bin/core-obligations" --rules=1 '--request=main::check#s2.assert.1' "$in/core.json" > "$tmp/text" || fail "report: a request without sources"
    { grep -q '"location":"src/main.mkt@[0-9][0-9]*","site":2' "$tmp/text" && grep -q '"text":null' "$tmp/text"; } || fail "report: another request without sources"
    # The other verdicts, in another order than the obligations, and one obligation without any.
    describe "--report=$in/mixed.txt"
    for t in '"totals":{"assumed":1,"open":2,"proved":1,"refuted":1,"total":5}' \
        '"reason":"rejected","status":"open","title":"assertion `(main::previous(int(n#0)) < int(n#0))`"' \
        '"kind":"assert","location":"src/main.mkt:11:26","reason":null,"status":"refuted"' \
        '"kind":"assert","location":"src/main.mkt:11:40","reason":"no_evidence","status":"open"' \
        '"units":\[{"assumed":1,"kind":"function","open":1,"proved":0,"refuted":0,"total":2,"unit":"main::check"},{"assumed":0,"kind":"function","open":1,"proved":1,"refuted":1,"total":3,"unit":"main::main"}\]'; do
        grep -q -- "$t" "$tmp/text" || fail "report: the report lacks $t"
    done
    # The report has the order of the obligations. The first verdict for one of them counts, and a
    # verdict for another identity is nothing.
    reports() {
        "$bin/core-obligations" --rules=1 --report="$1" "$tmp/core.json" > "$tmp/text" || fail "report: $1"
        shift
        for t do grep -q -- "$t" "$tmp/text" || { cat "$tmp/text" >&2; fail "report: a report lacks $t"; }; done
    }
    "$bin/assemble" "$here/cases/assert_pair.core" > "$tmp/core.json" || fail "report: assert_pair does not assemble"
    seven=sha256:0707070707070707070707070707070707070707070707070707070707070707
    printf 'accepted\tmain::g#s1.assert.1\t%s\tpropext\nrefuted\tunknown\nopen\tmain::f#s0.assert.1\trejected\nrefuted\tmain::g#s1.assert.1\n' "$seven" > "$tmp/verdicts"
    reports "$tmp/verdicts" '"id":"main::f#s0.assert.1".*"reason":"rejected","status":"open".*"axioms":\["propext"\],"evidence":"'"$seven"'".*"id":"main::g#s1.assert.1".*"status":"proved"' \
        '"totals":{"assumed":0,"open":1,"proved":1,"refuted":0,"total":2}'
    sed 1q "$tmp/verdicts" > "$tmp/verdict"
    reports "$tmp/verdict" '"id":"main::f#s0.assert.1".*"reason":"no_evidence","status":"open".*"id":"main::g#s1.assert.1".*"status":"proved"'
    # A verdict on a goal that depends on the ledger is an assumption.
    "$bin/assemble" "$in/ledger.core" > "$tmp/core.json" || fail "report: the ledger does not assemble"
    for i in 'helper#s1' 'op#s1' 'uses_axiom#s1' 'clean#s0'; do printf 'accepted\tmain::%s.assert.1\t%s\tpropext\n' "$i" "$seven"; done > "$tmp/verdicts"
    reports "$tmp/verdicts" '"schema":"makoto.proof_report.v0","subject":{"kind":"makoto_package","name":"one"},"totals":{"assumed":3,"open":0,"proved":1,"refuted":0,"total":4}' \
        '"evidence":"'"$seven"'"[^{}]*"id":"main::clean#s0.assert.1"[^{}]*"status":"proved"'
    : > "$tmp/verdicts"
    reports "$tmp/verdicts" '"assumptions":\[{"id":"main::ax","kind":"axiom"[^{}]*},{"id":"main::helper#s0","kind":"assume"[^{}]*}\]' \
        '"obligations":\[{[^{}]*"reason":"no_evidence"' '"totals":{"assumed":0,"open":4,"proved":0,"refuted":0,"total":4}'
    # Inside a dispatch function a goal has the place of the statement, which is that of the first
    # coercion. Elsewhere it has the place of the clause, which is unknown here.
    "$bin/assemble" "$in/dispatch.core" > "$tmp/arm.json" || fail "report: the dispatch does not assemble"
    for name in '{fn#0123456789abcdef}::call' arm '{fn#0123}::call' '{fn#0123456789ABCDEF}::call'; do
        place=null
        [ "$name" != '{fn#0123456789abcdef}::call' ] || place='"src/main.mkt@40"'
        sed 's/"files":\[\]/"files":["src\/main.mkt"]/; s/"name":"arm"/"name":"'"$name"'"/; s/\("site":[0-9]*,"span":\){"file":4294967295,"hi":0,"lo":0}/\1{"file":0,"hi":52,"lo":40}/g' "$tmp/arm.json" > "$tmp/core.json"
        "$bin/core-obligations" --rules=2 --json "$tmp/core.json" > "$tmp/text" || fail "report: $name"
        for t in "\"id\":\"main::$name#s0.precondition.1\".*\"span\":$place}" '"id":"main::h#s0.precondition.1".*"span":null}'; do
            grep -q "$t" "$tmp/text" || { cat "$tmp/text" >&2; fail "report: a goal of $name has another place"; }
        done
    done
    echo "obligations: 3 explanations, 2 requests and a proof report are those of the reference, and 5 more reports have the given verdicts"
}

# Lean on the generated modules: the pinned version, the fixed options and an own
# build of the library, so that formal/lean/.lake is neither used nor changed.
in_lean() { env -i LEAN_PATH="$library${1:+:$1}" "$sysroot/bin/lean" -M6144 -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 $2; }
lean_library() {
    library=$bin/lean-library
    own=$({ "$sysroot/bin/lean" --version; cat "$root/formal/lean/Makoto/Prelude.lean" "$root"/formal/lean/Makoto/Proof/*.lean; } > "$tmp/library"; sha256_of "$tmp/library")
    [ "$(cat "$library/complete" 2>/dev/null || :)" != "$own" ] || return 0
    mkdir -p "$library/Makoto/Proof"
    for m in Prelude Proof/Termination Proof/SeqSimp Proof/Seq Proof/WordSimp Proof/Word Proof/Auto; do
        (cd "$root/formal/lean" && env -i LEAN_PATH="$library" "$sysroot/bin/lean" -M6144 -R . -o "$library/Makoto/$m.olean" "Makoto/$m.lean") > "$tmp/text" 2>&1 || { cat "$tmp/text" >&2; fail "Makoto/$m.lean does not elaborate"; }
    done
    echo "$own" > "$library/complete"
}
# rendered NAME CORE [RULES]: the modules of a program in $tmp/lean/NAME.
rendered() {
    dir=$tmp/lean/$1
    mkdir -p "$dir/MakotoPkg"
    "$bin/assemble" "$2" > "$tmp/core.json" || fail "$1 does not assemble"
    "$bin/core-obligations" --rules="${3:-1}" --definitions "$tmp/core.json" > "$dir/MakotoPkg/Defs.lean" || fail "$1: definitions"
    "$bin/core-obligations" --rules="${3:-1}" --goals "$tmp/core.json" > "$dir/MakotoPkg/Goals.lean" || fail "$1: goals"
    "$bin/core-obligations" --rules="${3:-1}" --digests "$tmp/core.json" > "$dir/goals.txt" || fail "$1: digests"
}
# Any message of Lean is a refusal.
elaborates() {
    for m in Defs Goals; do
        (cd "$1" && in_lean "$1" "-R . -o MakotoPkg/$m.olean MakotoPkg/$m.lean") > "$1/text" 2>&1 || return 1
        [ ! -s "$1/text" ] || return 1
    done
}
# lean/NAME.txt has proofs of goals, and values for the variables of goals that are false.
theorems() {
    printf 'import Makoto.Proof.Auto\nimport MakotoPkg.Goals\n'
    cat "$here/lean/counterexample.txt"
    LC_ALL=C awk '
        function finish(  i, line) {
            if (bad == "") return
            line = "  have hc := h"
            for (i = 1; i <= vars[bad]; i++) { if (!((bad, i) in value)) { print "no value" > "/dev/stderr"; exit 1 } line = line " (" value[bad, i] ")" }
            for (i = 1; i <= facts[bad]; i++) line = line " (by cm)"
            printf "theorem refute_G%s : \302\254 MakotoPkg.Goals.G%s := by\n  unfold MakotoPkg.Goals.G%s\n  intro h\n%s\n  revert hc\n  cm_claim\n", bad, bad, bad, line
            bad = ""
        }
        FILENAME == ARGV[1] { number[$2] = substr($1, 2); next }
        FILENAME == ARGV[2] && /^def G[0-9]+ / { at = substr($2, 2); vars[at] = facts[at] = 0; next }
        FILENAME == ARGV[2] && /^    \(h[0-9]+ : / { facts[at]++; next }
        FILENAME == ARGV[2] && /^  \342\210\200 \(/ && !vars[at] {
            line = $0
            while (match(line, /\([A-Za-z0-9_]+ : /)) { place[at, substr(line, RSTART+1, RLENGTH-4)] = ++vars[at]; line = substr(line, RSTART+RLENGTH) }
            next
        }
        FILENAME == ARGV[2] || /^;/ { next }
        /^(prove|refute) / {
            finish()
            if (!($2 in number)) { print "no goal " $2 > "/dev/stderr"; exit 1 }
            if ($1 == "refute") bad = number[$2]
            else printf "theorem proof_G%s : MakotoPkg.Goals.G%s := by\n  unfold MakotoPkg.Goals.G%s\n", number[$2], number[$2], number[$2]
            next
        }
        bad != "" {
            if (!((bad, $1) in place)) { print "no variable " $1 > "/dev/stderr"; exit 1 }
            value[bad, place[bad, $1]] = substr($0, index($0, " = ")+3)
            next
        }
        { print }
        END { finish() }' "$1/goals.txt" "$1/MakotoPkg/Goals.lean" "$2"
}
# proves DIR FILE: Lean accepts the theorems of a file, none of them with a gap.
proves() {
    theorems "$1" "$2" > "$1/Proofs.lean" || fail "$2 does not fit the goals"
    (cd "$1" && in_lean "$1" Proofs.lean) > "$1/text" 2>&1 && ! grep -q 'error\|sorry' "$1/text"
}
# broken NAME FILE CHANGE TEXT: a changed module is refused with this message.
broken() {
    rm -rf "$tmp/lean/changed"
    mkdir -p "$tmp/lean/changed/MakotoPkg"
    cp "$tmp/lean/$1"/MakotoPkg/*.lean "$tmp/lean/changed/MakotoPkg/"
    sed "$3" "$tmp/lean/$1/MakotoPkg/$2.lean" > "$tmp/lean/changed/MakotoPkg/$2.lean"
    if cmp -s "$tmp/lean/$1/MakotoPkg/$2.lean" "$tmp/lean/changed/MakotoPkg/$2.lean"; then fail "lean: $3 changes nothing in $1"; fi
    if elaborates "$tmp/lean/changed"; then fail "lean: $1 with $3 elaborates"; fi
    grep "MakotoPkg/$2.lean:[0-9]*:[0-9]*: error" "$tmp/lean/changed/text" > /dev/null && grep -qi "$4" "$tmp/lean/changed/text" || { cat "$tmp/lean/changed/text" >&2; fail "lean: $1 with $3: another refusal"; }
    changes=$((changes+1))
}
part_lean() {
    sysroot=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0
    if [ ! -x "$sysroot/bin/lean" ]; then
        [ -z "$named" ] || fail "cannot run lean: the pinned Lean 4.30.0 is absent"
        echo "obligations: SKIPPED lean: the pinned Lean 4.30.0 is absent" >&2
        return 0
    fi
    "$sysroot/bin/lean" --version | grep -q 'version 4\.30\.0,' || fail "lean: $sysroot is not Lean 4.30.0"
    lean_library
    programs=0 goals=0 proved=0 refuted=0 changes=0
    sed 's/(store lo t_next)/(store lo mid)/' "$here/cases/binary_search.core" > "$tmp/lo_mid.core"
    if cmp -s "$tmp/lo_mid.core" "$here/cases/binary_search.core"; then fail "lean: the search did not change"; fi
    for core in "$here"/cases/*.core "$here"/lean/*.core "$tmp/lo_mid.core"; do
        name=$(basename "$core" .core)
        rules=1
        [ "$name" != linked_walk ] || rules=2
        rendered "$name" "$core" "$rules"
        case "$name" in
            unused_recursive_let|wildcard_match_self_call)
                # The definition calls itself with the same argument, so Lean refuses it. The goal
                # for that call does not mention the definition, and it is false.
                if elaborates "$dir"; then fail "lean: $name elaborates"; fi
                grep -q 'MakotoPkg/Defs.lean:[0-9]*:[0-9]*: error' "$dir/text" || { cat "$dir/text" >&2; fail "lean: $name: another refusal"; }
                awk '$3 == "termination" { exit } { n++ } END { exit n != 0 }' "$dir/goals.txt" || fail "lean: $name: the first goal is another one"
                { printf 'import Makoto.Prelude\n'; awk '/^def G1 /,/^$/' "$dir/MakotoPkg/Goals.lean"; printf 'theorem open_goal : \302\254 G1 := by\n  unfold G1\n  intro h\n  have := h 1 (by decide)\n  omega\n'; } > "$dir/Open.lean"
                if grep -q MakotoPkg "$dir/Open.lean"; then fail "lean: the goal of $name uses the definition"; fi
                (cd "$dir" && in_lean "" Open.lean) > "$dir/text" 2>&1 && [ ! -s "$dir/text" ] || { cat "$dir/text" >&2; fail "lean: $name: the goal is not refuted"; }
                refuted=$((refuted+1))
                continue ;;
        esac
        elaborates "$dir" || { cat "$dir/text" >&2; fail "lean: $name does not elaborate"; }
        programs=$((programs+1))
        goals=$((goals+$(grep -c '^def G' "$dir/MakotoPkg/Goals.lean" || :)))
        [ -f "$here/lean/$name.txt" ] || continue
        proves "$dir" "$here/lean/$name.txt" || { cat "$dir/text" >&2; fail "lean: the theorems of $name"; }
        proved=$((proved+$(grep -c '^prove ' "$here/lean/$name.txt" || :)))
        refuted=$((refuted+$(grep -c '^refute ' "$here/lean/$name.txt" || :)))
    done
    [ "$programs $proved $refuted" = "24 24 10" ] || fail "lean: $programs programs, $proved proofs and $refuted counterexamples instead of 24, 24 and 10"
    # Changed text is refused, and a changed goal keeps its proof from working.
    broken get_or_zero Goals 's/(x0_i : Int)/(x9_i : Int)/' 'unknown identifier'
    broken get_or_zero Goals 's/^def G2 /def G1 /' 'already been declared'
    broken get_or_zero Goals 's/ → *$/ ∧/' 'error'
    broken used_recursive_let Defs 's/ - (1 : Int)/ + (1 : Int)/' 'error'
    broken linked_walk Defs 's/ := node\.1\.1\.1$/&.1/' 'error'
    rendered divide_true "$here/lean/divide_true.core"
    sed 's/= (-2 : Int)$/= (-3 : Int)/' "$dir/MakotoPkg/Goals.lean" > "$tmp/Goals.lean"
    if cmp -s "$tmp/Goals.lean" "$dir/MakotoPkg/Goals.lean"; then fail "lean: the goal did not change"; fi
    cp "$tmp/Goals.lean" "$dir/MakotoPkg/Goals.lean"
    elaborates "$dir" || { cat "$dir/text" >&2; fail "lean: the changed goal does not elaborate"; }
    if proves "$dir" "$here/lean/divide_true.txt"; then fail "lean: the proof of another goal is accepted"; fi
    echo "obligations: Lean elaborates $goals goals of $programs programs, $proved are proved and $refuted refuted, and $((changes+1)) changed modules are refused"
}

for part do
    case "$part" in
        programs|goldens|stored|contracts|closed|rules|cases|pins|refused|tools|support|report|lean) "part_$part" ;;
        *) fail "unknown part $part" ;;
    esac
done
