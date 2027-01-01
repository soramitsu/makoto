#!/bin/sh
# Check the replay of native evidence.
#   check.sh COMPILER [PART ...]
# The parts are kernel, programs, cases, replay, releases, refused, open, changed, store, search
# and observe. All of them run by default. Set KEEP to a directory to keep the programs between
# runs, and OPTIMIZE for their C compiler flags.
#
# evidence/NAME.txt holds what the reference archived for a release of NAME:
# the build of its checker, then the evidence of each obligation in order. The
# Core is crates/makoto-core/tests/golden/NAME.core.json, or for the other
# packages evidence/NAME.core.json or toolchain/obligations/contracts/NAME.core.json,
# which the front end of the reference wrote. programs/ holds small sources, most of
# them from the tests of the reference: see part_changed.
set -eu
compiler=${1:?usage: check.sh COMPILER [PART ...]}
shift
[ "$#" -gt 0 ] || set -- kernel programs cases replay releases refused open changed store search observe
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case "$compiler" in /*) ;; *) if [ -x "$compiler" ]; then compiler=$PWD/$compiler; else compiler=$root/$compiler; fi ;; esac
here=$root/toolchain/nativeproof
cores=$root/crates/makoto-core/tests/golden
audited=$root/formal/lean/audit/NativeProof/scalar_sources/fixture/core.json
tmp=$(mktemp -d "${TMPDIR:-/tmp}/nativeproof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${KEEP:-$tmp/bin}
mkdir -p "$bin"
fail() { echo "nativeproof: $*" >&2; exit 1; }
sha256_of() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -d ' ' -f 1; }

core="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/validate/val_print toolchain/base/diag"
interpreter="big body builtin cases code contract eval exec heap model normal run sched state types world"
generator="term class names world render spec linked defs state wd same host init place call exec profile ledger items contract goals report"
definitions="closed datatypes bodies copy alpha schemas unfold big equations induction ground interval footprint context range"
evidence="digest json number text value"
rules="abstract affine arithmetic_classes audited big_integers calculation cases cert classes closed collections compute conditionals congruence constructor context countdown cuts defs discrete discrete_ranges division encoding equalities exact expand finite frame_parts frames function_bounds goal grid guarded_data guarded_push guards host instances instantiate integers invert joined kernel lifted linear_slice lists logic lower map maps masks num observations observed open options order packed parts path pointwise polynomial predicates prefix prefix_copy prefix_fold prefixes premises prep prepare products radix ranges read_chain reads receipts record_cases record_paths records recursive refute refuted rejected relational returns rows scalar_rows sequences sequent specialize split steps store stored sums term translate transport tree truncation windows word_fields words"
standard="binary64 bytes byte_index byte_writer decimal file_args file_buffer file_snapshot float_shortest fs hex json json_object json_string json_text json_value little_endian path sha256 unicode utf8"
program() {
    name=$1 main=$2
    shift 2
    [ -x "$bin/$name" ] || (cd "$root" && sh toolchain/build-tool.sh "$compiler" "$main" "$bin/$name" --tests "$bin/$name-tests" --std "$standard" -- "$@")
}
modules() { prefix=$1; shift; for m do printf 'toolchain/%s%s ' "$prefix" "$m"; done; }

# The audited digest names the Core that the replay runs, and the source of that
# Core is unchanged since the review. The digest is written here a second time,
# as the reference had it in AUDITED_CORE_DIGEST. A new one needs a new review.
part_kernel() {
    pin=db6860d9d492a2278cf94b849b62ee0dbff425b088c700edca29baa2206c5001
    grep -q "b\"$pin\"" "$here/np_audited.mkt" || fail "the audited digest is not the reviewed one"
    { printf 'makoto.core.v1\000'; tr -d '\n' < "$audited"; } > "$tmp/tagged"
    [ "$(sha256_of "$tmp/tagged")" = "$pin" ] || fail "the stored checker is not the audited one"
    [ "$(sha256_of "$root/crates/kamotsu/src/native_proof/kernel.mkt")" = 063479f6ed21a4b1d1bc26abc75fd5c479bb9b1904d32aedf7c46a5ab95d937a ] || fail "the source of the arithmetic checker changed"
    echo "nativeproof: the stored arithmetic checker has the audited digest"
}

# shellcheck disable=SC2046,SC2086
part_programs() {
    shared="$core $(modules interp/int_ $interpreter) $(modules obligations/ob_ $generator $definitions) $(modules certify/cert_ $evidence) $(modules nativeproof/np_ $rules)"
    program native-proof toolchain/nativeproof/main.mkt $shared $(modules nativeproof/np_ base check codec)
    program rules toolchain/nativeproof/cases.mkt $shared toolchain/validate/val_asm toolchain/obligations/ob_case $(modules nativeproof/np_ base text try codec helpers samples random)
    program assemble toolchain/obligations/assemble.mkt toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/validate/val_print toolchain/validate/val_asm
}

part_cases() {
    "$bin/native-proof-tests" || fail "a test in a module failed"
    "$bin/rules-tests" || fail "a test of the case runner failed"
    for f in "$here"/cases/*.cases; do "$bin/rules" "$f" "$audited" || fail "$(basename "$f") failed"; done
}

core_of() {
    for own in "$here/evidence/$1.core.json" "$root/toolchain/obligations/contracts/$1.core.json" "$cores/$1.core.json"; do
        [ ! -f "$own" ] || return 0
    done
    fail "no program $1"
}

# Every obligation of the seven released packages, of a small package for the
# translations pointwise_store and polynomial, of examples/0.2/settlement,
# whose goals need the preparation of version 4, of a package with closed
# tests, whose manifest names makoto-linear/5, and of five packages with
# contract cases and models.
part_replay() {
    replayed <<LIST
transfer 28 1
fill 54 1
search 53 1
mask 11 1
codec 52 1
divrem 42 1
ledger 77 1
store 20 1
settlement 6 2
closed 10 2 --closed-tests
finite 8 2
models 1 2
symbolic 13 2
widecases 39 2
widerel 31 2
LIST
    [ "$total" = 445 ] || fail "$total obligations instead of 445"
}

# The releases of examples/0.2/router, split and sorted: record cases, record sequences,
# closed constructors, guarded data and contiguous ranges. They take longer.
part_releases() {
    for name in router split sorted; do
        gzip -dc "$here/evidence/$name.txt.gz" > "$tmp/$name.txt"
        gzip -dc "$here/evidence/$name.core.json.gz" > "$tmp/$name.core.json"
    done
    replayed <<LIST
router 101 2
split 394 2
sorted 907 2
LIST
    [ "$total" = 1402 ] || fail "$total obligations instead of 1402"
}

# replayed: every obligation of the packages in the list is accepted with the evidence of
# the reference, and has the same bindings.
replayed() {
    total=0
    while read -r name count rules closed; do
        evidence=$here/evidence/$name.txt
        if [ -f "$tmp/$name.core.json" ]; then own=$tmp/$name.core.json evidence=$tmp/$name.txt; else core_of "$name"; fi
        "$bin/native-proof" --rules="$rules" $closed "$audited" "$evidence" "$own" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "$name is refused"; }
        [ "$(cat "$tmp/out")" = "$count obligations, $count accepted, 0 refused, 0 of them without a verdict" ] || { cat "$tmp/out" >&2; fail "$name: wrong totals"; }
        "$bin/native-proof" --rules="$rules" $closed --expected "$audited" "$evidence" "$own" | sed 's/,"translation":.*//' > "$tmp/expected"
        # The components and the cuts come between the base and the goal, and the
        # mark of a preparation between the identity and the profile. The steps of a
        # tree follow the profile. The receipt of a closed test has its own profile.
        sed '1d; s/,"components":\[[^]]*\]//; s/,"cuts":\[[^]]*\]//; s/,"steps":.*//; s/,"translation":.*//; s/,"prepared":true//; s/"makoto-linear\/5","test_reduction".*/"makoto-linear\/4"/; s/"makoto-linear\/4-[a-z-]*\/1"/"makoto-linear\/4"/' "$evidence" | cmp - "$tmp/expected" || fail "$name: the bindings differ"
        total=$((total+count))
        echo "nativeproof: $name has $count accepted obligations"
    done
}

refusals=0
# The package whose evidence is changed, and the options of its replay.
package=mask
mode=
# replay NAME [OPTION ...]: run on $tmp/evidence and $tmp/core. The answer has to
# abort, and it is left in $tmp/out.
replay() {
    name=$1
    shift
    if "$bin/native-proof" $mode "$@" "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/out" 2> "$tmp/err"; then fail "$name is accepted"; fi
    refusals=$((refusals+1))
}
# refuses NAME N TEXT: N obligations are refused, each with the text. The others stay accepted.
refuses() {
    replay "$1"
    [ "$(grep -c '^refused ' "$tmp/out" || :)" = "$2" ] || { cat "$tmp/out" >&2; fail "$1: not $2 refusals"; }
    [ "$(grep '^refused ' "$tmp/out" | grep -cF "$3" || :)" = "$2" ] || { cat "$tmp/out" >&2; fail "$1: another reason"; }
}
# rejects NAME TEXT: the whole program or bundle is refused with the text.
rejects() {
    replay "$1"
    grep -qF "$2" "$tmp/out" || { cat "$tmp/out" >&2; fail "$1: another reason"; }
    if grep -q '^refused \|^accepted \| accepted, ' "$tmp/out"; then fail "$1: part of an answer"; fi
}
# change SCRIPT: the evidence of the package, changed by a sed script.
change() { sed "$1" "$here/evidence/$package.txt" > "$tmp/evidence"; }
changed() {
    change "$2"
    if cmp -s "$tmp/evidence" "$here/evidence/$package.txt"; then fail "$1 changes nothing"; fi
    refuses "$1" "$3" "$4"
}
# The evidence of one obligation of $tmp/core: its bindings, a translation and weights.
forge() {
    printf '%064d\n' 0 > "$tmp/evidence"
    "$bin/native-proof" --expected "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/bindings" || fail "no bindings"
    sed "s/,\"translation\":.*/,\"translation\":\"$1\",\"weights\":$2}/" "$tmp/bindings" >> "$tmp/evidence"
}
assemble() { printf '%s\n' "(package small)" "$@" > "$tmp/small.core"; "$bin/assemble" "$tmp/small.core" > "$tmp/core" || fail "a program does not assemble"; }

part_refused() {
    cp "$cores/mask.core.json" "$tmp/core"
    other="native evidence does not match the regenerated profile, base or obligation"
    zero=0000000000000000000000000000000000000000000000000000000000000000
    # Changed evidence.
    changed "a weight of zero" '2s/"weights":\[\[1\]\]/"weights":[[0]]/' 1 "Makoto rejected the arithmetic witness"
    changed "a missing branch" '2s/"weights":.*/"weights":[]}/' 1 "native evidence has the wrong number of branches"
    changed "another branch" '2s/"weights":\[/&[1],/' 1 "native evidence has the wrong number of branches"
    changed "another weight" '2s/"weights":\[\[/&1,/' 1 "Makoto rejected the arithmetic witness"
    changed "another profile" 's/makoto-linear\/3/makoto-linear\/4/' 11 "$other"
    changed "one other profile" '4s/makoto-linear\/3/makoto-linear\/2/' 1 "$other"
    changed "another base" "3s/\"base\":\"sha256:[0-9a-f]*/\"base\":\"sha256:$zero/" 1 "$other"
    changed "another goal" "3s/\"goal\":\"sha256:[0-9a-f]*/\"goal\":\"sha256:$zero/" 1 "$other"
    changed "another identity" '3s/#s0\.assert\.1/#s0.assert.2/' 1 "$other"
    changed "another build of the checker" "1s/.*/$zero/" 11 "$other"
    # Another form of the same evidence.
    changed "a space" '2s/,"goal"/, "goal"/' 1 "noncanonical native evidence"
    changed "another order of the fields" '2s/^{\("base":"[^"]*"\),\("goal":"[^"]*"\)/{\2,\1/' 1 "noncanonical native evidence"
    changed "an empty list of cuts" '2s/,"goal"/,"cuts":[]&/' 1 "noncanonical native evidence"
    changed "a preparation that is false" '2s/,"profile"/,"prepared":false&/' 1 "noncanonical native evidence"
    # Text that is no evidence.
    changed "an unknown field" '2s/,"goal"/,"axiom":true&/' 1 "invalid native evidence"
    changed "a field twice" '2s/,\("goal":"[^"]*"\)/&,\1/' 1 "invalid native evidence"
    changed "a missing field" '2s/,"translation":"[a-z]*"//' 1 "invalid native evidence"
    changed "a negative weight" '2s/\[\[1\]\]/[[-1]]/' 1 "invalid native evidence"
    changed "a weight that is no integer" '2s/\[\[1\]\]/[[1.5]]/' 1 "invalid native evidence"
    changed "a weight outside the canonical numbers" '2s/\[\[1\]\]/[[9223372036854775808]]/' 1 "invalid native evidence"
    changed "a weight over 64 bits" '2s/\[\[1\]\]/[[18446744073709551616]]/' 1 "invalid native evidence"
    changed "a leading zero" '2s/\[\[1\]\]/[[01]]/' 1 "invalid native evidence"
    changed "text after the evidence" '2s/$/ {}/' 1 "invalid native evidence"
    changed "an unfinished text" '2s/}$//' 1 "invalid native evidence"
    changed "an empty text" '2s/.*//' 1 "invalid native evidence"
    changed "an unknown translation" '2s/"translation":"[a-z]*"/"translation":"trusted"/' 1 "invalid native evidence"
    # Selections that the translation does not have.
    changed "cuts without a prefix derivation" '2s/,"goal"/,"cuts":[1]&/' 1 "unexpected native prefix selections"
    changed "steps without a tree" '2s/,"translation"/,"steps":["guards"]&/' 1 "unexpected native proof tree"
    changed "components of a simple translation" '2s/,"goal"/,"components":["direct"]&/' 1 "unexpected native component selections"
    changed "a preparation outside version 4" '2s/,"profile"/,"prepared":true&/' 1 "native goal preparation outside makoto-linear/4"
    changed "a prefix derivation without cuts" '2s/"translation":"[a-z]*"/"translation":"pruned"/' 1 "invalid native prefix derivation"
    # A list that does not fit the obligations.
    change '3{h;d;}; 4G'
    refuses "two obligations in the other order" 2 "$other"
    change '$d'
    refuses "a missing obligation" 1 "invalid native evidence"
    { cat "$here/evidence/mask.txt"; sed -n 12p "$here/evidence/mask.txt"; } > "$tmp/evidence"
    replay "an obligation twice"
    grep -q "there is evidence without an obligation" "$tmp/out" || fail "an obligation twice: another reason"
    change '1s/^.//'
    rejects "a short digest of the checker" "are not valid"
    # More than a mebibyte, and none of it read.
    awk 'NR == 2 { sub(/\[\[1\]\]}$/, ""); printf "%s[[1", $0; for (i = 0; i < 524288; i++) printf ",1"; print "]]}"; next } { print }' "$here/evidence/mask.txt" > "$tmp/evidence"
    refuses "evidence over the byte limit" 1 "native proof exceeds the evidence byte limit"

    # Another program for the same evidence.
    change ''
    cp "$cores/transfer.core.json" "$tmp/core"
    replay "the evidence of another package"
    if grep -q '^accepted ' "$tmp/out"; then fail "the evidence of another package is accepted"; fi
    cp "$cores/mask.core.json" "$tmp/core"
    replay "the other rule set" --rules=2 --list
    [ "$(grep -cF "$other" "$tmp/out")" = 11 ] || fail "evidence for rules 1 is accepted for rules 2"
    printf '{}' >> "$tmp/core"
    rejects "a program with text after it" "are not valid"
    head -c 9000 "$cores/mask.core.json" > "$tmp/core"
    rejects "an unfinished program" "are not valid"

    # A true statement, a false one with the same evidence, and a false one whose
    # evidence names the right goal.
    assemble '(lemma main::above ((x int)) (requires (> x 0)) (ensures (>= x 1)) (proof))'
    forge direct '[[1,1]]'
    "$bin/native-proof" "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/out" || { cat "$tmp/out" >&2; fail "a true statement is refused"; }
    cp "$tmp/evidence" "$tmp/true"
    assemble '(lemma main::above ((x int)) (requires (> x 0)) (ensures (>= x 2)) (proof))'
    cp "$tmp/true" "$tmp/evidence"
    refuses "a changed statement" 1 "$other"
    for w in 0,0 0,1 1,0 1,1 1,2 2,1 9223372036854775807,9223372036854775807; do
        forge direct "[[$w]]"
        refuses "a false statement with the weights $w" 1 "Makoto rejected the arithmetic witness"
    done
    # The largest u64 fails at decoding, before the arithmetic checker runs.
    forge direct '[[18446744073709551615,18446744073709551615]]'
    refuses "a false statement with two maximum u64 weights" 1 "invalid native evidence"
    for t in expanded contextual focused bounds congruence computed grounded relational abstract integer_relations function_bounds affine arithmetic_classes affine_classes bounded_words integer_cuts focused_cuts predicate_facts sliced sparse thin concrete_encodings recursive_core recursive frames read_chain packed_word frame_observations guarded_calculation rejected_cell call_footprint checked_call_value frame_return copy_step lifted_products polynomial pointwise_store; do
        for w in 1 1,1 1,1,1; do forge "$t" "[[$w]]"; refuses "a false statement by $t" 1 "main::above"; done
    done

    # A component names a translation that needs steps, prefixes or components of its own.
    package=widerel mode=--rules=2
    core_of "$package"
    cp "$own" "$tmp/core"
    for t in components cases induction case_components discrete_ranges discrete_cases contract_cases inverted_cases finite_range control word_cases; do
        changed "$t inside of a composite translation" '16s/"components":\["sparse"\]/"components":["'"$t"'"]/' 1 "a component derivation requires its leaf selections"
    done
    changed "a tree inside of a composite translation" '16s/"components":\["sparse"\]/"components":["tree"]/' 1 "a derivation tree requires its proof steps"
    changed "a prefix derivation inside of a composite translation" '16s/"components":\["sparse"\]/"components":["pruned"]/' 1 "prefix derivation requires explicit prefix selections"
    package=mask mode=

    # Bounds that are used up leave the obligation open.
    parts= ; for i in 1 2 3 4 5 6 7 8; do parts="$parts (requires (|| (== x$i 1) (== x$i 2)))"; done
    assemble "(lemma main::many ((x1 int) (x2 int) (x3 int) (x4 int) (x5 int) (x6 int) (x7 int) (x8 int) (y int)) $parts (ensures (>= y 1)) (proof))"
    forge direct '[[1]]'
    refuses "256 branches" 1 "native proof limit: number of branches"
    vars= ; parts=0 ; i=0
    while [ "$i" -lt 65 ]; do vars="$vars (v$i int)"; parts="(+ $parts v$i)"; i=$((i+1)); done
    assemble "(lemma main::wide ($vars) (requires (> $parts 0)) (ensures (>= $parts 1)) (proof))"
    forge direct '[[1,1]]'
    refuses "65 variables" 1 "native proof limit"

    # The translation of recursive calls may have 128 branches. An equality below
    # has eight of them and a bound has one. A list too few shows the number, and
    # the reference gives these verdicts and reasons as well.
    down='(spec main::down ((n int)) int rec (decreases n) (is (ite (<= n 0) 0 (main::down (- n 1)))))'
    for goal in 15,7,127 16,0,128 16,1,129; do
        equalities=${goal%%,*} bounds=${goal#*,} count=${goal##*,}
        bounds=${bounds%,*}
        parts= ; i=0
        while [ "$i" -lt "$equalities" ]; do
            part="(== (+ (+ (+ (* 2 a) (* 2 d)) (* 2 e)) (+ y $i)) $((30+i)))"
            parts=${parts:+"(&& $parts $part)"}; parts=${parts:-$part}; i=$((i+1))
        done
        i=0
        while [ "$i" -lt "$bounds" ]; do parts="(&& $parts (<= b $((5+i))))"; i=$((i+1)); done
        lemma="(lemma main::sum ((a int) (b int) (c int) (d int) (e int) (n int) (y int)) (requires (|| (<= a b) (<= a c))) (requires (|| (<= d b) (<= d c))) (requires (|| (<= e b) (<= e c))) (requires (<= b 5)) (requires (<= c 5)) (requires (>= (+ (+ a d) e) 15)) (requires (<= n 0)) (requires (== y (main::down n))) (ensures $parts) (proof))"
        { printf '; A limit.\n== %s branches\n(package small)\n%s\n%s\n--\ngoal main::sum#d.lemma.1\nby direct no\nby recursive ' "$count" "$down" "$lemma"
          if [ "$count" -le 128 ]; then echo yes; else echo "refused native proof limit: recursive equality branches"; fi; } > "$tmp/limit.cases"
        "$bin/rules" "$tmp/limit.cases" "$audited" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "$count branches: another answer"; }
        assemble "$down" "$lemma"
        for lists in $((count-1)) "$count"; do
            forge direct '[[1,1]]'
            weights=$(awk -v n="$lists" 'BEGIN { while (n-- > 1) printf "[1],"; print "[1]" }')
            sed "3s/\"translation\":.*/\"translation\":\"recursive\",\"weights\":[$weights]}/" "$tmp/evidence" > "$tmp/lists"
            mv "$tmp/lists" "$tmp/evidence"
            reason="Makoto rejected the arithmetic witness"
            [ "$lists" = "$count" ] || reason="native evidence has the wrong number of branches"
            [ "$count" -le 128 ] || reason="native proof limit: recursive equality branches"
            refuses "$lists lists for $count branches" 1 "$reason"
        done
    done

    # Definitions and programs that are not supported.
    # The reasons are those of the reference, which also admits the countdown.
    lemma='(lemma main::above ((x int)) (requires (> x 0)) (ensures (>= x 1)) (proof))'
    assemble '(spec main::gap ((n int)) int rec (decreases n) (is (ite (== n 0) 0 (main::gap (- n 1)))))' "$lemma"
    forge direct '[[1,1]]'
    rejects "a recursion without a lower bound" "cannot admit the recursive specification definition \`main::gap\`: recursive call lacks the required lower bound for its measure"
    assemble '(spec main::same ((n int)) int rec (decreases n) (is (ite (<= n 0) 0 (main::same n))))' "$lemma"
    forge direct '[[1,1]]'
    rejects "a recursion that repeats its argument" "cannot admit the recursive specification definition \`main::same\`: recursive integer argument does not strictly decrease"
    assemble '(spec main::down ((n int)) int rec (decreases n) (is (ite (<= n 0) 0 (main::down (- n 1)))))' "$lemma"
    forge direct '[[1,1]]'
    "$bin/native-proof" "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "a countdown is refused"; }
    [ "$(cat "$tmp/out")" = "2 obligations, 2 accepted, 0 refused, 0 of them without a verdict" ] || fail "a countdown: wrong totals"
    assemble '(fn main::f ((a-b u8)) () (requires (> (lift a-b) 0)) (do (assert true) (return)))'
    rejects "a name outside the alphabet" "the program is refused: U0001"

    # The arithmetic checker.
    change ''
    cp "$cores/mask.core.json" "$tmp/core"
    sed 's/"main"/"mein"/' "$audited" > "$tmp/kernel"
    for k in "$tmp/kernel" "$cores/mask.core.json" /dev/null; do
        if "$bin/native-proof" "$k" "$tmp/evidence" "$tmp/core" > "$tmp/out" 2> "$tmp/err"; then fail "another arithmetic checker is accepted"; fi
        if grep -q 'accepted' "$tmp/out"; then fail "another arithmetic checker runs"; fi
        refusals=$((refusals+1))
    done
    closed_tests
    contracts
    echo "nativeproof: $refusals changed inputs are refused"
}

# rebound: $tmp/core is a changed program. The evidence of the package is refused for it.
# $tmp/evidence then has the same proofs with the right bindings.
rebound() {
    change ''
    replay "the evidence of the program before a change" --list
    if grep -q '^accepted ' "$tmp/out"; then fail "the evidence of the program before a change is accepted"; fi
    "$bin/native-proof" $mode --expected "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/bindings" || fail "no bindings"
    sed 's/,"profile":.*//' "$tmp/bindings" > "$tmp/head"
    sed '1d; s/.*"id":"[^"]*"//' "$tmp/evidence" > "$tmp/tail"
    { sed 1q "$here/evidence/$package.txt"; paste -d '\0' "$tmp/head" "$tmp/tail"; } > "$tmp/evidence"
}
# falsified N ID TEXT: the changed assertion ID is refused with the text. It is a premise of
# later goals, whose old weights may no longer fit, so N obligations are refused in all.
falsified() {
    rebound
    replay "a changed program with the right bindings"
    [ "$(grep -c '^refused ' "$tmp/out" || :)" = "$1" ] || { cat "$tmp/out" >&2; fail "$2 with a wrong value: not $1 refusals"; }
    grep -qxF "refused  $2: $3" "$tmp/out" || { cat "$tmp/out" >&2; fail "$2 with a wrong value: another answer"; }
}

# Contract cases and models. A goal that a contract decides has evidence under
# the profile of that rule only.
contracts() {
    mode=--rules=2
    other="native evidence does not match the regenerated profile, base or obligation"
    package=finite
    core_of finite
    cp "$own" "$tmp/core"
    changed "a contract case without weights" '3s/\[\[1\]\]/[]/' 1 "native evidence has the wrong number of branches"
    changed "a contract case under the ordinary profile" '3s/4-finite-contracts\/1/4/' 1 "$other"
    changed "a contract case as a model" '3s/finite-contracts/contract-models/' 1 "$other"
    changed "a contract case as a symbolic model" '3s/finite-contracts/symbolic-models/' 1 "$other"
    changed "a contract case of a later version" '3s/finite-contracts\/1/finite-contracts\/2/' 1 "$other"
    changed "a contract case that is not prepared" '3s/"prepared":true,//' 1 "$other"
    changed "a contract case for another goal" '5s/"profile":"makoto-linear\/4"/"prepared":true,"profile":"makoto-linear\/4-finite-contracts\/1"/' 1 "finite contract cases do not establish the assertion"
    sed 's/{"Int":"7"}/{"Int":"6"}/' "$own" > "$tmp/core"
    falsified 5 window::check_sample#s2.assert.1 "finite contract cases do not establish the assertion"
    package=models
    core_of models
    cp "$own" "$tmp/core"
    changed "a contract model without weights" '2s/\[\[1\]\]/[]/' 1 "native evidence has the wrong number of branches"
    changed "a contract model under the ordinary profile" '2s/4-contract-models\/1/4/' 1 "$other"
    changed "a contract model as a case" '2s/contract-models/finite-contracts/' 1 "$other"
    changed "a contract model that is not prepared" '2s/"prepared":true,//' 1 "$other"
    sed 's/{"Int":"42"}/{"Int":"1"}/' "$own" > "$tmp/core"
    falsified 1 window::sample#s3.assert.1 "contract models do not establish the assertion"
    package=symbolic
    core_of symbolic
    cp "$own" "$tmp/core"
    changed "a symbolic model that is not prepared" '9s/"prepared":true,//' 1 "$other"
    changed "a symbolic model under the ordinary profile" '9s/4-symbolic-models\/1/4/' 1 "window::inspect#s6.assert.1"
    changed "a symbolic model of a later version" '9s/symbolic-models\/1/symbolic-models\/2/' 1 "$other"
    changed "a preparation without a rule" '9s/4-symbolic-models/4-other-models/' 1 "$other"
    changed "a symbolic model as the state of a test" '9s/symbolic-models/contract-models/' 1 "contract models do not establish the assertion"
    changed "a symbolic model at a goal without one" '4s/"profile":"makoto-linear\/4"/"prepared":true,"profile":"makoto-linear\/4-symbolic-models\/1"/' 1 "no symbolic contract application"
    changed "a symbolic model with weights of zero" '9s/1\([],]\)/0\1/g' 1 "Makoto rejected the arithmetic witness"
    sed 's/{"Int":"9"}/{"Int":"8"}/' "$own" > "$tmp/core"
    falsified 1 window::wrapper#s1.postcondition.1 "native evidence has the wrong number of branches"
    package=mask
    mode=
}

# The receipts of closed tests. Lines 3, 4, 9 and 11 hold one.
closed_tests() {
    package=closed
    mode="--rules=2 --closed-tests"
    cp "$here/evidence/closed.core.json" "$tmp/core"
    zero=0000000000000000000000000000000000000000000000000000000000000000
    other="native evidence does not match the regenerated profile, base or obligation"
    receipt="closed-test evidence does not match the regenerated profile, base or obligation"
    changed "fewer steps" '3s/"steps":10/"steps":9/' 1 "closed-test reduction differs from the checked execution"
    changed "more steps" '9s/"steps":42/"steps":43/' 1 "closed-test reduction differs from the checked execution"
    changed "a visit that did not happen" '4s/"visits":0/"visits":1/' 1 "closed-test reduction differs from the checked execution"
    changed "a visit less" '9s/"visits":3/"visits":2/' 1 "closed-test reduction differs from the checked execution"
    changed "a receipt with weights" '3s/"translation":"closed_test"/&,"weights":[[1]]/' 1 "invalid native evidence"
    changed "a receipt without visits" '3s/,"visits":1//' 1 "invalid native evidence"
    changed "a receipt for the ordinary profile" '3s/makoto-linear\/5/makoto-linear\/4/' 1 "$receipt"
    changed "a receipt with another base" "3s/\"base\":\"sha256:[0-9a-f]*/\"base\":\"sha256:$zero/" 1 "$receipt"
    changed "a receipt with another goal" "3s/\"goal\":\"sha256:[0-9a-f]*/\"goal\":\"sha256:$zero/" 1 "$receipt"
    changed "a receipt with another identity" '3s/#s2\.assert/#s3.assert/' 1 "$receipt"
    changed "a receipt with a space" '3s/,"goal"/, "goal"/' 1 "noncanonical closed-test evidence"
    changed "a receipt for another kind of goal" '2s/"translation".*/"test_reduction":{"steps":10,"visits":1},"translation":"closed_test"}/' 1 "invalid native evidence"
    changed "ordinary evidence for the profile of a receipt" '5s/makoto-linear\/4/makoto-linear\/5/' 1 "$other"
    change '3{h;d;}; 4G'
    refuses "two receipts in the other order" 2 "$receipt"
    # The goals of closed tests exist only when the root manifest asks for them.
    change ''
    mode=--rules=2
    replay "receipts without closed tests" --list
    [ "$(grep -c '^refused .*: invalid native evidence$' "$tmp/out" || :)" = 4 ] || { cat "$tmp/out" >&2; fail "receipts without closed tests: another reason"; }
    # The base covers the goals of all obligations, so the others change with it.
    [ "$(grep -c "^refused .*: $other\$" "$tmp/out" || :)" = 6 ] || { cat "$tmp/out" >&2; fail "receipts without closed tests: the base is the same"; }
    mode="--rules=1 --closed-tests"
    replay "closed tests in the first edition"
    if grep -q '^accepted ' "$tmp/out"; then fail "closed tests in the first edition are accepted"; fi
    # The test fails for another implementation, whose right bindings do not help.
    mode="--rules=2 --closed-tests"
    sed 's/{"Return":{"value":{"Const":{"Int":{"ty":"U8","value":"7"}/{"Return":{"value":{"Const":{"Int":{"ty":"U8","value":"6"}/' "$here/evidence/closed.core.json" > "$tmp/core"
    if cmp -s "$tmp/core" "$here/evidence/closed.core.json"; then fail "the program did not change"; fi
    rebound
    refuses "a changed program with the right bindings" 4 "test did not reduce completely with true assertions"
    package=mask
    mode=
}

# Evidence that names a rule which does not fit the goal leaves the obligation open. The
# reasons are those of the reference.
part_open() {
    n=0
    cp "$cores/mask.core.json" "$tmp/core"
    package=mask
    while read -r t reason; do
        changed "the translation $t" "2s/\"translation\":\"[a-z]*\"/\"translation\":\"$t\"/" 1 "$reason"
        n=$((n+1))
    done <<'END'
recursive no observed recursive application
frames native evidence has the wrong number of branches
read_chain no guarded read-equality path
packed_word no matching checked word reassembly
frame_observations no applicable guarded cell observations
guarded_calculation no matching guarded calculation
rejected_cell no witnessed contradiction in the rejected predicate
call_footprint no matching read footprint
checked_call_value no matching read footprint
frame_return no applicable successful return decomposition
copy_step no applicable guarded cell observations
lifted_products lifted products outside the big integer interpretation
polynomial unsupported polynomial conclusion
pointwise_store pointwise store does not establish this prefix
END
    while read -r t reason; do
        changed "the translation $t" "2s/,\"goal\"/,\"components\":[\"direct\"]&/; 2s/\"translation\":\"[a-z]*\"/\"translation\":\"$t\"/" 1 "$reason"
        n=$((n+1))
    done <<'END'
finite_range no small boundary and single-variable word operation
discrete_ranges no observed numeric enumeration match
END
    echo "nativeproof: $n rules that do not fit leave the obligation open"
}

src=$here/programs
front_end() { [ -x "$bin/makotoc" ] || KEEP="$bin" sh "$root/toolchain/front/check.sh" "$compiler" makotoc; }

# In addition to their original witnesses, two programs have witnesses
# from the archived S0 of package-tests/check.sh with a different build.
# Search uses the latter. Replay checks both sets and the empty rows.
witness_file() {
    case $1 in
        goals_proof|goals_proof1) echo "$src/$1.s0.txt" ;;
        *) echo "$src/$1.txt" ;;
    esac
}

# Check each archived verdict, including the IDs of open obligations.
verdicts() {
    status=0
    "$bin/native-proof" --rules="$rules" --list "$audited" "$1" "$tmp/core" > "$tmp/out" 2> "$tmp/err" || status=$?
    set -- $open
    if { [ "$status" -ne 0 ] && [ "$#" -eq 0 ]; } ||
        { [ "$status" -eq 0 ] && [ "$#" -ne 0 ]; } ||
        [ "$(grep -c '^accepted ' "$tmp/out" || :)" != "$((count-$#))" ] ||
        [ "$(grep -c '^refused  ' "$tmp/out" || :)" != "$#" ]; then
        cat "$tmp/out" "$tmp/err" >&2
        fail "$name: expected $((count-$#)) of $count accepted (status $status)"
    fi
    for id do
        # The space-separated inventory spells spaces in trait IDs as +.
        case $id in *+*) id=$(printf %s "$id" | tr '+' ' ') ;; esac
        grep -qF "refused  $id: " "$tmp/out" || fail "$name: expected refusal of $id"
    done
}

# A coverage report can prove individual goals of an unadmitted definition.
# The checker must still refuse the whole program, even before reading rows.
unadmitted() {
    why='unsupported recursive measure'
    if "$bin/native-proof" --rules="$rules" --list "$audited" "$reference" "$tmp/core" > "$tmp/out" 2> "$tmp/err"; then
        fail "$name: admitted $1"
    fi
    printf 'native-proof: cannot admit the recursive specification definition `%s`: %s\n' "$1" "$why" > "$tmp/want"
    cmp "$tmp/want" "$tmp/out" || { cat "$tmp/out" "$tmp/err" >&2; fail "$name: wrong refusal"; }
    [ -x "$bin/proof-stage" ] || sh "$root/toolchain/prove/build.sh" "$compiler" "$bin/proof-stage"
    head -n 1 "$reference" > "$tmp/build"
    report=$tmp/$name.coverage
    "$bin/proof-stage" --coverage --rules="$rules" "--output=$report" "$audited" "$tmp/build" "$tmp/core"
    printf '%s: %s\n' "$1" "$why" | cmp - "$report/unadmitted" || fail "$name: missing admission error"
    # Each of the four cases has one open ID. Check every ID, digest and
    # status in the order pinned by goals.txt, including the proved goals.
    awk -v id="$2" '{ print $1, $2, ($1 == id ? "open" : "proved"); seen += ($1 == id) }
        END { exit seen != 1 }' "$tmp/goals" > "$tmp/want" || fail "$name: missing open obligation $2"
    awk '{ gsub(/},{/, "}\n{"); print }' "$report/report.json" |
        sed -n 's/.*"goal":"\([^"]*\)","id":"\([^"]*\)".*"status":"\([^"]*\)".*/\2 \1 \3/p' > "$tmp/actual"
    diff "$tmp/want" "$tmp/actual" || fail "$name: coverage differs"
}

# package_core: the Core in $tmp/core of the program $name with the rule set $rules, made from
# the source $base and its changed lines.
package_core() {
    rm -rf "$tmp/package"
    mkdir -p "$tmp/package/src"
    printf '[package]\nname = "proofs"\nversion = "0.1.0"\nedition = "2027"\n[toolchain]\nmakoto = "0.%s.0"\nproof_profile = "makoto-linear/%s"\n' "$rules" "$((rules+2))" > "$tmp/package/Kamotsu.toml"
    [ ! -f "$src/$base.proof.mkt" ] || cp "$src/$base.proof.mkt" "$tmp/package/src/main.proof.mkt"
    source=$src/$base.mkt target=$tmp/package/src/main.mkt
    if [ -f "$src/$base.data.mkt" ]; then
        cp "$source" "$target"
        cp "$src/$base.data.mkt" "$tmp/package/src/data.mkt"
        source=$src/$base.spec.mkt target=$tmp/package/src/data.spec.mkt
    fi
    if [ -f "$src/$name.mkt" ] && [ ! -f "$src/$base.data.mkt" ]; then cp "$src/$name.mkt" "$target"
    else
        LC_ALL=C awk -F '\t' -v name="$name" '
            FILENAME == ARGV[1] { if ($1 == name) { line[$2] = substr($0, length($1)+length($2)+3); n++ } next }
            FNR in line { print line[FNR]; n--; next }
            { print }
            END { exit n != 0 }' "$src/changes.txt" "$source" > "$target" || fail "$name: a change without a line"
    fi
    # The capabilities that the source uses.
    granted=
    for capability in alloc net thread; do
        if grep -Eq "uses ([a-z]+, )*$capability" "$tmp/package/src/main.mkt"; then
            [ -n "$granted" ] || echo '[capabilities]' >> "$tmp/package/Kamotsu.toml"
            granted=1
            echo "$capability = true" >> "$tmp/package/Kamotsu.toml"
        fi
    done
    "$bin/makotoc" emit-core --std "$root/std" "$tmp/package" > "$tmp/core" 2> "$tmp/err" || { cat "$tmp/err" >&2; fail "$name does not compile"; }
}

# programs/NAME.mkt is a source, NAME.proof.mkt its proofs and NAME.txt the evidence of
# the reference. A program with examples has them in NAME.spec.mkt, the specification of its
# module NAME.data.mkt. changes.txt gives lines of the changed programs NAME.vK, in the
# specification if there is one. Most of them have a false statement. goals.txt has for
# each program the rule set, the number of obligations, the digest of the lines
# "ID GOAL-DIGEST" of the reference, and the obligations that the reference leaves open.
# An admission:NAME prefix identifies a recursive definition that prevents
# whole-program replay. The ID after it is the goal left open by coverage.
#
# The goals of every program have to be those of the reference. Check the
# archived verdicts and the whole-program admission refusals separately.
# With the bindings of NAME.vK, the checker must reject NAME's evidence for
# each obligation that the reference leaves open.
part_changed() {
    set -f
    front_end
    true=0 false=0 altered=0 denied=0
    other="does not match the regenerated profile, base or obligation"
    while read -r name rules count list open; do
        base=${name%.v*}
        package_core
        reference=$(witness_file "$base")
        "$bin/native-proof" --rules="$rules" --expected "$audited" "$reference" "$tmp/core" > "$tmp/bindings" || fail "$name has no goals"
        sed 's/.*"goal":"\([^"]*\)","id":"\([^"]*\)".*/\2 \1/' "$tmp/bindings" > "$tmp/goals"
        [ "$(grep -c . "$tmp/goals" || :)" = "$count" ] && [ "$(sha256_of "$tmp/goals")" = "$list" ] || fail "$name: the goals differ"
        if [ "$name" = "$base" ]; then
            case $open in
                admission:*)
                    set -- $open
                    [ "$#" = 2 ] || fail "$name: expected a definition and one open obligation"
                    unadmitted "${1#admission:}" "$2"
                    denied=$((denied+1))
                    continue ;;
            esac
            if [ "$reference" != "$src/$name.txt" ]; then
                verdicts "$src/$name.txt"
                sed '2,$s/.*//' "$src/$name.txt" > "$tmp/empty"
                if "$bin/native-proof" --rules="$rules" --list "$audited" "$tmp/empty" "$tmp/core" > "$tmp/out" 2> "$tmp/err"; then
                    fail "$name: accepted empty evidence"
                fi
                [ "$(grep -c '^refused  ' "$tmp/out" || :)" = "$count" ] || fail "$name: missing refusals for empty evidence"
            fi
            verdicts "$reference"
            true=$((true+1))
            changed_evidence
            continue
        fi
        # The evidence for the identity in NAME, or else of the first obligation with a preparation.
        LC_ALL=C awk '
            function part(s, key) { return match(s, "\"" key "\":\"[^\"]*\"") ? substr(s, RSTART, RLENGTH) : "" }
            function put(s, key, value) { match(s, "\"" key "\":\"[^\"]*\""); return substr(s, 1, RSTART-1) value substr(s, RSTART+RLENGTH) }
            FILENAME == ARGV[1] { if (FNR == 1) print; else if ($0 != "") { own[part($0, "id")] = $0; if (any == "" || (/"prepared":true/ && any !~ /"prepared":true/)) any = $0 } next }
            { s = part($0, "id") in own ? own[part($0, "id")] : any
              print put(put(put(s, "base", part($0, "base")), "goal", part($0, "goal")), "id", part($0, "id")) }' "$reference" "$tmp/bindings" > "$tmp/evidence"
        "$bin/native-proof" --rules="$rules" --list "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/out" 2>/dev/null || :
        for id in $open; do
            grep -F "refused  $id: " "$tmp/out" > "$tmp/line" || { cat "$tmp/out" >&2; fail "$name: false evidence for $id is accepted"; }
            if grep -qF "$other" "$tmp/line"; then fail "$name: $id is refused for its bindings only"; fi
            false=$((false+1))
        done
    done < "$src/goals.txt"
    set +f
    [ "$denied" = 4 ] || fail "$denied unadmitted programs"
    echo "nativeproof: $true programs replayed, $denied unadmitted, $false obligations of changed programs and $altered changed proofs refused"
}

# Prepared evidence of the reference with another profile, without its mark, with a branch
# more and with weights of zero.
changed_evidence() {
    want=$(grep -c '"prepared":true' "$reference" || :)
    [ "$want" -gt 0 ] || return 0
    for change in 's/makoto-linear\/4-[a-z0-9-]*\/1/makoto-linear\/4-fold-step\/1/; s/"profile":"makoto-linear\/4"/"profile":"makoto-linear\/4-fold-step\/1"/' \
        's/"prepared":true,//' 's/"weights":\[/&[1],/' ': a
s/\(\[[0,]*\)[1-9][0-9]*\([],]\)/\10\2/; t a'; do
        case "$name $change" in fold\ *fold-step*) continue ;; esac
        sed "/\"prepared\":true/ { $change
}" "$reference" > "$tmp/evidence"
        "$bin/native-proof" --rules="$rules" --list "$audited" "$tmp/evidence" "$tmp/core" > "$tmp/out" 2>/dev/null || :
        grep -n '"prepared":true' "$reference" | sed 's/:.*"id":"\([^"]*\)".*/ \1/' > "$tmp/prepared"
        while read -r line id; do
            sed -n "${line}p" "$reference" > "$tmp/one"
            sed -n "${line}p" "$tmp/evidence" | cmp -s - "$tmp/one" && continue
            grep -qF "refused  $id: " "$tmp/out" || { cat "$tmp/out" >&2; fail "$name: changed evidence for $id is accepted: $change"; }
            altered=$((altered+1))
        done < "$tmp/prepared"
    done
}

# searches.txt names one goal of programs/ or evidence/ for each profile and translation that the
# reference used there. The search of toolchain/nativesearch has to find its evidence for
# them, byte for byte, which only a replay by this checker lets out.
part_search() {
    front_end
    [ -x "$bin/native-search" ] || KEEP="$bin" sh "$root/toolchain/nativesearch/check.sh" "$compiler" mask
    n=0
    while read -r name rules id; do
        base=$name
        case "$name" in
            evidence/*) core_of "${name#evidence/}"; evidence=$here/$name.txt ;;
            *) package_core; own=$tmp/core evidence=$(witness_file "$name") ;;
        esac
        "$bin/native-search" --rules="$rules" --id="$id" "$audited" "$evidence" "$own" > "$tmp/out" 2> "$tmp/err" || { cat "$tmp/out" "$tmp/err" >&2; fail "search: $name: $id stays open"; }
        grep -F "\"id\":\"$id\"" "$evidence" > "$tmp/one" || fail "search: $name has no evidence for $id"
        cmp -s "$tmp/one" "$tmp/out" || { cut -c1-600 "$tmp/one" "$tmp/out" >&2; fail "search: $name: other evidence for $id"; }
        n=$((n+1))
    done < "$src/searches.txt"
    [ "$n" = "$(grep -c . "$src/searches.txt")" ] && [ "$n" -gt 0 ] || fail "search: $n searches"
    echo "nativeproof: the search finds the evidence of the reference for $n goals"
}

# The observer of toolchain/nativeproof/observe against outputs of the reference.
# examples/0.2/kvstore with the library packages that it links, from closed_store.rs and
# collections_tests.rs. 34 of the 40 goals of its examples compare stores and have evidence
# under the profile for closed stores. The other six are about the bytes of a key, so that
# profile does not apply. Six refinement goals need the recursive definitions of both
# modules: a definition that is not admitted refuses the whole program.
store_core() {
    "$bin/makotoc" emit-core --std "$tmp/library" "$1" > "$2" 2> "$tmp/err" || { cat "$tmp/err" >&2; fail "the store does not compile"; }
    "$bin/native-proof" --rules=2 --expected "$audited" "$src/closedst.txt" "$2" > "$2.goals" || fail "the store has no goals"
    [ "$(grep -c '"id":"kvstore::@example[0-9]*#d[.]example[.]' "$2.goals")" = 40 ] || fail "the store does not have 40 goals of examples"
}
# store_replay CORE PREPARED WEIGHTS ACCEPTED: one line for each goal, empty for one without evidence.
store_replay() {
    { head -n 1 "$src/closedst.txt"
      LC_ALL=C sed -E '/"id":"kvstore::@example[0-9]*#d[.]example[.]/ {
s/,"profile":.*/'"$2"',"profile":"makoto-linear\/4-closed-store\/1","translation":"direct","weights":'"$3"'}/
b
}
/"id":"(kvstore::view|kvstore::restore|kvstore::replay|kvstore::origin|collections::include_entries|collections::singleton_table)#d[.]refinement[.]1"/ {
s/,"profile":.*/,"prepared":true,"profile":"makoto-linear\/4-structural-wf\/1","translation":"direct","weights":[[1]]}/
b
}
s/.*//' "$1.goals"; } > "$tmp/evidence"
    "$bin/native-proof" --rules=2 --list "$audited" "$tmp/evidence" "$1" > "$tmp/out" 2>/dev/null || :
    [ "$(grep -c '^accepted .*#d[.]refinement[.]1$' "$tmp/out" || :)" = 6 ] || fail "the store: a structural refinement is refused"
    grep '^[a-z]*  *kvstore::@example[0-9]*#d[.]example[.]' "$tmp/out" > "$tmp/examples" || :
    [ "$(grep -c . "$tmp/examples")" = 40 ] && [ "$(grep -c '^accepted ' "$tmp/examples" || :)" = "$4" ] || { cat "$tmp/examples" >&2; fail "the store: other than $4 examples are accepted"; }
    [ "$(grep -c '^accepted ' "$tmp/out" || :)" = "$(($4+6))" ] || fail "the store: a goal without evidence is accepted"
}
part_store() {
    front_end
    mkdir "$tmp/library"
    # The modules of the library packages are below std/NAME/src.
    for f in "$root"/std/*.mkt "$root"/std/text/src/*.mkt "$root"/std/collections/src/*.mkt "$root"/std/uint/src/*.mkt "$root"/std/bigint/src/*.mkt; do cp "$f" "$tmp/library/"; done
    spec=$root/examples/0.2/kvstore/src/kvstore.spec.mkt
    cp -R "$root/examples/0.2/kvstore" "$tmp/store"
    store_core "$tmp/store" "$tmp/store.core"
    store_replay "$tmp/store.core" ',"prepared":true' '[[1]]' 34
    store_replay "$tmp/store.core" '' '[[1]]' 0
    store_replay "$tmp/store.core" ',"prepared":true' '[]' 0
    # Exchange == and != in each of the 13 examples. That changes the goal of its outcome. The
    # goals of its preconditions stay true. The evidence names the changed goals, so only the
    # replay of the arithmetic can refuse it.
    LC_ALL=C sed '/^example /,$ {
s/ == / @@ /
s/ != / == /
s/ @@ / != /
}' "$spec" > "$tmp/store/src/kvstore.spec.mkt"
    [ "$(diff "$spec" "$tmp/store/src/kvstore.spec.mkt" | grep -c '^>')" = 13 ] || fail "the store: not every example is changed"
    store_core "$tmp/store" "$tmp/negated.core"
    store_replay "$tmp/negated.core" ',"prepared":true' '[[1]]' 21
    [ "$(grep -c ': Makoto rejected the arithmetic witness$' "$tmp/examples" || :)" = 13 ] || { cat "$tmp/examples" >&2; fail "the store: a false example is refused for another reason"; }
    echo "nativeproof: 34 examples of a store are accepted, none without the preparation or the weights, and 13 false ones are refused"
}
part_observe() {
    [ -x "$bin/proof-observe" ] || MAKOTO_SEED=$compiler sh "$here/observe/build.sh" "$bin/proof-observe"
    sh "$here/observe/check.sh" "$bin/proof-observe"
}

for part do
    case "$part" in
        kernel|programs|cases|replay|releases|refused|open|changed|store|search|observe) "part_$part" ;;
        *) fail "unknown part $part" ;;
    esac
done
