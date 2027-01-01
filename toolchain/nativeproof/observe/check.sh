#!/bin/sh
# Check the observer of native proofs against stored outputs of the reference.
#   check.sh PROGRAM [PART ...]
# PROGRAM comes from build.sh. The parts are traces, receipts, identity,
# printer and refused. All of them run by default.
#
# cases/NAME.core is the Core of a small package, which the front end of the
# reference wrote. cases/NAME.trace is what the export of the reference wrote
# for one goal of it, without the Core of the arithmetic checker. That export
# is older than the format: the members `expected` and `mixedSource` are
# missing. The other expected values are the literals of its tests and
# fixtures of formal/lean/audit/NativeProof.
set -eu
program=${1:?usage: check.sh PROGRAM [PART ...]}
shift
[ "$#" -gt 0 ] || set -- traces receipts identity printer refused
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
audit=$(CDPATH='' cd "$here/../../../formal/lean/audit/NativeProof" && pwd -P)
kernel=$audit/scalar_sources/fixture/core.json
build=0000000000000000000000000000000000000000000000000000000000000001
case $program in /*) ;; *) program=$PWD/$program ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/observe-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "observe: $*" >&2; exit 1; }
if command -v sha256sum >/dev/null; then digest() { sha256sum | cut -d ' ' -f 1; }
else digest() { shasum -a 256 | cut -d ' ' -f 1; }; fi

# without NAME NEXT: a canonical object without one member. NEXT is the text
# after it.
without() {
    LC_ALL=C NAME="\"$1\":" NEXT=$2 awk '{
        at = index($0, ENVIRON["NAME"])
        if (!at) exit 1
        rest = substr($0, at)
        end = index(rest, ENVIRON["NEXT"])
        if (!end) exit 1
        print substr($0, 1, at - 1) substr(rest, end + 1)
    }'
}
# text NAME < TRACE: a string member without escapes.
text() { LC_ALL=C sed -n "s/.*\"$1\":\"\\([^\"]*\\)\".*/\\1/p"; }

# evidence NAME [WEIGHTS]: search for evidence of the goal of a case, and give
# it the weights of the reference or these.
evidence() {
    goal=$(text id < "$here/cases/$1.trace") selector=$(text selector < "$here/cases/$1.trace")
    weights=${2:-$(sed 's/.*"weights"://; s/}$//' "$here/cases/$1.trace")}
    "$program" witness --rules=1 "--goal=$goal" "--selector=$selector" "--build=$build" "$here/cases/$1.core" > "$tmp/found" ||
        fail "$1: no witness"
    sed 's/"weights":.*//' "$tmp/found" | tr -d '\n' > "$tmp/evidence"
    printf '"weights":%s}' "$weights" >> "$tmp/evidence"
}
# trace NAME: replay that evidence.
trace() {
    "$program" replay --rules=1 "--goal=$goal" "--evidence=$tmp/evidence" "--kernel=$kernel" "--build=$build" "$here/cases/$1.core"
}

part_traces() {
    for name in direct contextual division equivalence recursive nonzero roundtrip apart; do
        evidence "$name"
        trace "$name" > "$tmp/$name.trace" || fail "$name is refused"
        # The checker comes back in as it is stored.
        { printf '"kernel":'; tr -d '\n' < "$kernel"; printf ','; } > "$tmp/member"
        LC_ALL=C awk 'NR == FNR { member = $0; next }
            { at = index($0, member); if (!at) exit 1
              print substr($0, 1, at - 1) substr($0, at + length(member)) }' "$tmp/member" "$tmp/$name.trace" > "$tmp/rest" ||
            fail "$name: another arithmetic checker"
        without expected ',"goal":{' < "$tmp/rest" | without mixedSource ',"selector":' > "$tmp/actual" || fail "$name: a member is missing"
        cmp "$here/cases/$name.trace" "$tmp/actual" || fail "$name: another trace"
        id=$(text id < "$here/cases/$name.trace") goal_digest=$(text digest < "$here/cases/$name.trace")
        base=$(sed 's/.*"base":"\([^"]*\)".*/\1/' "$tmp/evidence")
        grep -Fq "\"expected\":{\"base\":\"$base\",\"goal\":\"$goal_digest\",\"id\":\"$id\",\"profile\":\"makoto-linear/3\"}," "$tmp/$name.trace" ||
            fail "$name: another expectation"
        echo "observe: $name has the trace of the reference"
    done
}

# release NAME: a release record with the evidence of the case, in $tmp/NAME.ofuda.
release() {
    tagged=$({ printf 'makoto.evidence.v1\000'; cat "$tmp/evidence"; } | digest)
    base=$(sed 's/.*"base":"\([^"]*\)".*/\1/' "$tmp/evidence")
    rm -rf "$tmp/$1.evidence"
    mkdir "$tmp/$1.evidence"
    cp "$tmp/evidence" "$tmp/$1.evidence/$tagged"
    printf '{"base":"%s","obligations":[{"evidence":"sha256:%s","goal":"%s","id":"%s"}],"toolchain":{"kernel":{"build":"sha256:%s"}}}\n' \
        "$base" "$tagged" "$(text digest < "$here/cases/$1.trace")" "$goal" "$build" > "$tmp/$1.ofuda"
}
receipts() { "$program" receipts --rules=1 "--archive=$tmp/$1.ofuda" "--kernel=$kernel" "$here/cases/$1.core"; }

# The round trip of the reference: the observers agree on one released goal.
part_receipts() {
    name=roundtrip
    evidence $name
    release $name
    receipts $name > "$tmp/receipt" || fail "the released evidence is refused"
    [ "$(wc -l < "$tmp/receipt")" -eq 1 ] || fail "another number of receipts"
    # The graph is that of the replay without its goal.
    graph=$(sed 's/.*"dags":\[\(.*\)\],"definitions":.*/\1/' "$here/cases/$name.trace" | without goal ',"included":')
    [ "$(cat "$tmp/receipt")" = "{\"evidence\":\"sha256:$tagged\",\"graph\":$graph,\"id\":\"$goal\"}" ] || fail "another receipt"
    "$program" replay --rules=1 "--goal=$goal" "--archive=$tmp/$name.ofuda" "--kernel=$kernel" "$here/cases/$name.core" > "$tmp/released"
    trace $name | cmp - "$tmp/released" || fail "the evidence of the release has another trace"
    echo "observe: the receipt of a release agrees with the trace of its evidence"
}

part_identity() {
    # That fixture keeps only the statements.
    "$program" identity --rules=1 "$audit/execution/fixture/Loop.core" | sed 's/.*,"statements":/{"statements":/' > "$tmp/actual"
    [ "$(cat "$audit/execution/fixture/Loop.json")" = "$(cat "$tmp/actual")" ] || fail "the statements of Loop differ"
    name=roundtrip
    goal=$(text id < "$here/cases/$name.trace")
    printf '["%s"]' "$goal" > "$tmp/names"
    core=$here/cases/$name.core
    "$program" syntax --rules=1 "$core" > "$tmp/syntax"
    "$program" identity --rules=1 "--goal=$goal" "--goals=$tmp/names" --selector=direct "$core" > "$tmp/inventory"
    for member in definitions statement; do
        value=$(text $member < "$here/cases/$name.trace")
        [ -n "$value" ] || fail "no $member in the trace"
        for f in syntax inventory; do grep -Fq "\"$value\"" "$tmp/$f" || fail "$f has another $member"; done
    done
    branches=$(sed 's/^{"branches":\(.*\),"calls":.*/\1/' "$here/cases/$name.trace")
    grep -Fq "\"matrices\":$branches," "$tmp/inventory" || fail "the inventory has other branches"
    # The inventory, the syntax and the trace have the same premises and claim.
    # Each conjunct names its premise and its place there.
    evidence nonzero
    trace nonzero > "$tmp/traced" || fail "nonzero is refused"
    core=$here/cases/nonzero.core
    "$program" identity --rules=1 "--goal=$goal" "$core" > "$tmp/inventory"
    "$program" syntax --rules=1 "$core" > "$tmp/syntax"
    v=$(sed -n 's/.*"selected":{"binders":\[\[\([0-9]*\),"Int"\]\],.*/\1/p' "$tmp/inventory")
    [ -n "$v" ] || fail "the inventory has other binders"
    low='["Infix","Le",["Int","0"],["Var",'$v']]' high='["Infix","Le",["Var",'$v'],["Int","255"]]'
    more='["Infix","Gt",["Var",'$v'],["Int","5"]]' claim='["Infix","Ge",["Var",'$v'],["Int","6"]]'
    both="[[\"Infix\",\"And\",$low,$high],$more]"
    grep -Fq "\"claim\":$claim,\"conjuncts\":[[0,[0],$low],[0,[1],$high],[1,[],$more]],\"names\":[\"x0_a\"],\"premises\":2,\"rawPremises\":$both," "$tmp/inventory" ||
        fail "the inventory has other premises"
    grep -Fq "\"mixedSource\":{\"binders\":[[$v,\"Int\"]],\"claim\":$claim,\"hyps\":$both," "$tmp/traced" || fail "the trace has other premises"
    grep -Fq ",$both,$claim," "$tmp/syntax" || fail "the syntax has other premises"
    echo "observe: the inventories and the statement syntax agree with the reference"
}

part_printer() {
    "$program" printer > "$tmp/printer"
    # The literals of audit/statement_syntax/controls.rs.
    while IFS= read -r expected; do
        grep -Fq -- "$expected" "$tmp/printer" || fail "the printer controls lack: $expected"
    done <<'LIST'
"∀ (m0 : Int) (z0 : Int),\n  (h1 : ∀ z1 : Int, z1 = z1) →\n  let z2 : Int := let m1 : Int := m0; m1; (z2 = m0) ∧ (∃ z3 : Int, z3 = z2)",["m0","z0"]]
(@id (Option (List Unit)) (none : Option (List Unit)))
(if c2 : c1 then (c2 = c2) else (c2 = c2))
| some z0 => (z0 = x) | none => (x = x)
(((MakotoPkg.m_printer.sf_copy x).f_row).f_number)
((((¬False) ∧ True) ∨ True) → True) ↔ True
LIST
    for site in undeclared let_value dite_condition cdite_condition escaped_pattern premise_scope; do
        grep -Fq "[\"$site\"," "$tmp/printer" || fail "no control $site"
    done
    # Every binder of the shadowing case keeps its own number in the tree.
    numbers=$(LC_ALL=C sed -n 's/.*\["bindings",\[\[\[\([0-9]*\),\["Fixed","m0"\]\],.*\],\["Let",\[\([0-9]*\),\["MatchLet"\]\],\["Int"\],\["Let",\[\([0-9]*\),\["MatchLet"\]\],\["Int"\],.*\["Exists",\[\([0-9]*\),\["Fixed","m0"\]\],\["Int"\],\["Infix","Eq",.*/\1 \2 \3 \4/p' "$tmp/printer")
    [ "$(printf '%s\n' $numbers | sort -u | wc -l)" -eq 4 ] || fail "the shadowing case has other binders"
    set -- $numbers
    grep -Fq "[\"Let\",[$2,[\"MatchLet\"]],[\"Int\"],[\"Let\",[$3,[\"MatchLet\"]],[\"Int\"],[\"Var\",$1],[\"Var\",$3]],[\"Infix\",\"And\",[\"Infix\",\"Eq\",[\"Var\",$2],[\"Var\",$1]],[\"Exists\",[$4,[\"Fixed\",\"m0\"]],[\"Int\"],[\"Infix\",\"Eq\",[\"Var\",$4],[\"Var\",$2]]]]]" "$tmp/printer" ||
        fail "the shadowing case names other binders"
    echo "observe: the printer controls have the texts of the reference"
}

refusals=0
# refused WORDS OPTION ...: the program fails with a message that has these words.
refused() {
    words=$1
    shift
    if "$program" "$@" > "$tmp/out" 2> "$tmp/err"; then fail "accepted: $*"; fi
    grep -Fq -- "$words" "$tmp/err" || { cat "$tmp/err" >&2; fail "another refusal of: $*"; }
    refusals=$((refusals+1))
}
part_refused() {
    core=$here/cases/nonzero.core
    # A weight that does not cancel, as in the test of the reference.
    evidence nonzero '[[2,0,0,2]]'
    trace nonzero > "$tmp/actual" || fail "scaled weights are refused"
    grep -Fq '"weights":[[2,0,0,2]]' "$tmp/actual" || fail "other weights"
    grep -Fq '{"branches":[[["5","-1"],["255","-1"],["0","1"],["-6","1"]]],"calls":[{"cells":[0,5,0,1,1,0,1,6,0,0,1,0],"columns":2,"op":"contradiction","weights":[2,2]}],' "$tmp/actual" ||
        fail "the arithmetic checker got other rows"
    evidence nonzero '[[2,0,0,1]]'
    refused 'refuses the evidence' replay --rules=1 "--goal=$goal" "--evidence=$tmp/evidence" "--kernel=$kernel" "--build=$build" "$core"
    # The checker got the same rows with these weights and rejected them.
    grep -Fq '{"branches":[[["5","-1"],["255","-1"],["0","1"],["-6","1"]]],"calls":[{"cells":[0,5,0,1,1,0,1,6,0,0,1,0],"columns":2,"op":"contradiction","weights":[2,1]}]}' "$tmp/err" ||
        fail "the refusal does not name the rejected call"
    evidence nonzero
    # The same evidence for another build, for an unknown goal and with one more byte.
    other=${build%1}2
    refused 'refuses the evidence' replay --rules=1 "--goal=$goal" "--evidence=$tmp/evidence" "--kernel=$kernel" "--build=$other" "$core"
    refused 'no obligation' replay --rules=1 --goal=main::none "--evidence=$tmp/evidence" "--kernel=$kernel" "--build=$build" "$core"
    { cat "$tmp/evidence"; echo; } > "$tmp/longer"
    refused 'refuses the evidence' replay --rules=1 "--goal=$goal" "--evidence=$tmp/longer" "--kernel=$kernel" "--build=$build" "$core"
    # Another arithmetic checker, selector or list of goals.
    sed 's/"Add"/"Sub"/' "$kernel" > "$tmp/kernel"
    if cmp -s "$kernel" "$tmp/kernel"; then fail "the changed checker is the same"; fi
    refused 'not the audited one' replay --rules=1 "--goal=$goal" "--evidence=$tmp/evidence" "--kernel=$tmp/kernel" "--build=$build" "$core"
    refused 'translation' witness --rules=1 "--goal=$goal" --selector=none "--build=$build" "$core"
    printf '["%s","%s"]' "$goal" "$goal" > "$tmp/names"
    refused 'twice' identity --rules=1 "--goals=$tmp/names" "$core"
    printf '["main::none"]' > "$tmp/names"
    refused 'no obligation' identity --rules=1 "--goals=$tmp/names" "$core"
    refused 'no obligation' identity --rules=1 --goal=main::none "$core"
    refused 'not valid' identity --rules=1 --selector=direct "$core"
    # A release with a changed base, goal, evidence file or list.
    evidence roundtrip
    release roundtrip
    set -- receipts --rules=1 "--archive=$tmp/roundtrip.ofuda" "--kernel=$kernel" "$here/cases/roundtrip.core"
    echo >> "$tmp/roundtrip.evidence/$tagged"
    refused 'changed evidence' "$@"
    release roundtrip
    cp "$tmp/roundtrip.ofuda" "$tmp/good"
    sed 's/"base":"sha256:./"base":"sha256:x/' "$tmp/good" > "$tmp/roundtrip.ofuda"
    refused 'another base' "$@"
    sed 's/"goal":"sha256:./"goal":"sha256:x/' "$tmp/good" > "$tmp/roundtrip.ofuda"
    refused 'another goal' "$@"
    sed 's/"obligations":\[.*\],"toolchain"/"obligations":[],"toolchain"/' "$tmp/good" > "$tmp/roundtrip.ofuda"
    refused 'another number' "$@"
    refused 'footprint' frames --rules=1 "$core"
    echo "observe: $refusals changed inputs are refused"
}

for part do
    case $part in
        traces|receipts|identity|printer|refused) "part_$part" ;;
        *) echo "observe: no part $part" >&2; exit 2 ;;
    esac
done
