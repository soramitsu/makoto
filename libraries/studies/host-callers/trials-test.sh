#!/bin/sh
# Check the program of trials.sh and its scripts with small exports.
#   trials-test.sh TRIALS
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: trials-test.sh TRIALS" >&2; exit 2; }
case $1 in /*) trials=$1 ;; *) trials=$PWD/$1 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-trials.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
cd "$tmp"
count=0
fail() { echo "trials-test.sh: $1" >&2; [ ! -f out ] || cat out >&2; [ ! -f err ] || cat err >&2; exit 1; }
# want STATUS TEXT NAME COMMAND...  TEXT is in the output, or in the messages of
# a refusal.
want() {
    wanted=$1 text=$2 name=$3
    shift 3
    code=0
    "$@" > out 2> err || code=$?
    [ "$code" = "$wanted" ] || fail "$name: status $code"
    case $code in 0|3) shown=out ;; *) shown=err; [ -s err ] || fail "$name: no message" ;; esac
    [ -z "$text" ] || grep -qF -- "$text" "$shown" || fail "$name: expected $text"
    count=$((count + 1))
}
# edit FILE EXPRESSION  Change a file. An edit without effect is a mistake here.
edit() {
    sed "$2" "$1" > edited
    if cmp -s "$1" edited; then fail "$1: no change by $2"; fi
    cat edited > "$1"
}
sum() { found=$(shasum -a 256); echo "${found%% *}"; }

# ---- Exports
# package EXPORT NAME [DEPENDENCY]  A library with one module, named like it.
package() {
    mkdir -p "$1/$2/src"
    {
        printf '[package]\nname = "%s"\n[library]\nmodules = ["%s"]\n' "$2" "$2"
        printf '[toolchain]\nmakoto = "0.2.0"\nproof_profile = "makoto-linear/4"\n'
        [ -z "${3:-}" ] || printf '[dependencies]\n%s = { path = "../%s" }\n' "$3" "$3"
    } > "$1/$2/Kamotsu.toml"
    printf 'fn f() {\n}\n' > "$1/$2/src/$2.mkt"
}
# goal ID STATE [CLASS] [DIGEST] [TRANSLATION] [PROFILE] [MORE]  STATE is
# `proved` or the reason of an open goal. MORE is JSON for the row.
goal() {
    if [ "$2" = proved ]; then
        printf '%s\t%s\t%s\t%s\t%s\t-\t%s\n' "$1" "${3:-assert}" "${4:-a}" "${5:-direct}" "${6:-makoto-linear/4}" "${7:-}"
    else printf '%s\t%s\t%s\t-\t-\t%s\t%s\n' "$1" "${3:-assert}" "${4:-a}" "$2" "${7:-}"; fi
}
# coverage PACKAGE TREE PROFILE < GOALS  A report with one member on a line.
coverage() {
    awk -F '\t' -v package="$1" -v tree="$2" -v profile="$3" '
        function text(s) { return s == "-" ? "null" : "\"" s "\"" }
        function counts(names, n, seen,    i, s) {
            for (i = 1; i <= n; i++) s = s (i > 1 ? ", " : "") "\"" names[i] "\": " seen[names[i]]
            return "{" s "}"
        }
        {
            open = $4 == "-"
            if (open) { if (!($6 in why)) reasons[++r] = $6; why[$6]++ }
            else { if (!($4 in how)) ways[++w] = $4; how[$4]++; done++ }
            rows = rows (NR > 1 ? ",\n" : "") "{\"id\": \"" $1 "\", \"class\": \"" $2 "\", \"goal_digest\": \"" $3 "\", \"replayed\": " \
                (open ? "false" : "true") ", \"translation\": " text($4) ", \"evidence_profile\": " text($5) \
                ", \"open_reason\": " text($6) $7 "}"
        }
        END {
            printf "{\n\"package\": \"%s\",\n\"source_tree\": \"%s\",\n\"profile\": \"%s\",\n", package, tree, profile
            printf "\"definition_admission_error\": null,\n\"unadmitted_definitions\": [],\n"
            printf "\"total\": %d,\n\"replayed\": %d,\n\"open\": %d,\n", NR, done, NR - done
            printf "\"translation_counts\": %s,\n\"open_reasons\": %s,\n", counts(ways, w, how), counts(reasons, r, why)
            printf "\"obligations\": [\n%s\n]}\n", rows
        }'
}
# tree EXPORT ROOT  The digest that the program expects of the sources
tree() {
    coverage "$2" wrong makoto-linear/4 < /dev/null > "$1/coverage.json"
    for option in --closed-tests ''; do
        # shellcheck disable=SC2086
        "$trials" report f "$1" $option 2>&1 | sed -n 's/.*Expected \(sha256:[0-9a-f]*\)\. Rerun.*/\1/p'
    done
}

# The scripts take their lists and baselines from their own directory.
mkdir -p f/diagnostics f/contracts
printf '[services]\niroha = "a"\niroha_config = "a"\niroha_p2p = "a"\nother = "a"\n' > f/sources.toml
echo '{}' > f/contracts/inventory.json
cp "$here/report.sh" f/
cp "$here/diagnostics/check.sh" "$here/diagnostics/remaining.sh" f/diagnostics/

# ---- One trial
known=sha256:ae313fcfaaf698f9e01c04b8690c2f229f5e188edc077b563752401ab47fa7e3
package e iroha_p2p iroha_config
package e iroha_config
edit e/iroha_p2p/Kamotsu.toml 's/"iroha_p2p"\]/"peer"]/'
edit e/iroha_config/Kamotsu.toml 's/"iroha_config"\]/"config"]/'
rm e/*/src/*.mkt
printf 'fn run() {}\n' > e/iroha_p2p/src/peer.mkt
printf 'fn read() {}\n' > e/iroha_config/src/config.mkt
printf '// spec\n' > e/iroha_config/src/config.spec.mkt
printf '// proof\n' > e/iroha_config/src/config.proof.mkt
printf '[policy]\n' > e/iroha_config/Kotowari.toml
mkdir -p e/iroha_config/proofs/config
printf 'proof\n' > e/iroha_config/proofs/config/read.proof
{ goal 'peer::run#s1.assert.1' proved; goal 'config::read#s1.assert.1' 'no evidence'; } > goals
coverage iroha_p2p "$known" makoto-linear/4 < goals > good
cp good e/coverage.json
report() { "$trials" report f e "$@"; }

want 0 '1/2 including dependencies, 1/1 in the root modules' 'one trial' report
want 0 "Source tree $known" 'its sources' report
want 0 'Linked modules config (1)' 'its linked goals' report
want 1 '1 open obligation IDs' 'strict mode' report --require-complete
want 0 'peer replayed 1/1, open by class none' 'a complete module' report --module peer --module config
want 0 'config replayed 0/1, open by class 1 assert' 'an open module' report --module peer --module config
want 1 '1 open' 'strict mode with a module' report --require-complete --module peer
want 1 'No obligations for module conf' 'a part of a module name' report --module conf
want 0 'including dependencies' 'the script' sh f/report.sh "$trials" e
want 2 'usage' 'the script without an export' sh f/report.sh "$trials"
want 2 'wrong command' 'no command' "$trials"
want 2 'wrong command' 'an unknown option' report --all
want 2 'wrong command' 'an option without its value' report --module
want 2 'wrong command' 'changes without a previous report' report --open-changes new

# Every file belongs to the digest.
find e/iroha_p2p e/iroha_config -type f > files
[ "$(wc -l < files)" -eq 8 ] || fail 'another number of files'
while IFS= read -r file; do
    cp "$file" saved
    echo >> "$file"
    want 1 'Source tree mismatch' "a changed $file" report
    cp saved "$file"
done < files
printf 'x' > e/iroha_config/src/more.mkt
want 1 'Source tree mismatch' 'a new file' report
mv e/iroha_config/src/more.mkt e/iroha_config/src/peer.mkt
want 1 'Duplicate linked file' 'two files with one name' report
rm e/iroha_config/src/peer.mkt

# The good report must pass after the changes to its export are undone. Else a
# later refusal can have another cause.
intact() {
    cp good e/coverage.json
    want 0 'including dependencies' "the export after $1" report ${2:+"$2"}
}
# altered NAME EXPRESSION  A report with one change must be refused.
altered() {
    sed "$2" good > e/coverage.json
    if cmp -s good e/coverage.json; then fail "$1: no change"; fi
    want 1 '' "$1" report
    [ "$1" = 'another tree' ] || ! grep -q 'Source tree mismatch' err || fail "$1: another refusal"
}
intact 'changed files'
altered 'another package' 's/"package": "iroha_p2p"/"package": "iroha_config"/'
altered 'another tree' 's/"source_tree": "sha256:a/"source_tree": "sha256:b/'
altered 'another profile' 's|"profile": "makoto-linear/4",$|"profile": "makoto-linear/3",|'
altered 'a wrong total' 's/"total": 2/"total": 1/'
altered 'a count that is no number' 's/"replayed": 1,$/"replayed": true,/'
altered 'a wrong number of open goals' 's/"open": 1/"open": 0/'
altered 'an unadmitted definition' 's/"unadmitted_definitions": \[\]/"unadmitted_definitions": ["config::read"]/'
altered 'an admission error' 's/"definition_admission_error": null/"definition_admission_error": "config::read"/'
altered 'one goal twice' 's/config::read#s1/peer::run#s1/'
altered 'a boolean translation count' 's/{"direct": 1}/{"direct": true}/'
altered 'another translation count' 's/{"direct": 1}/{"tree": 1}/'
altered 'missing reasons' 's/"open_reasons": {.*}/"open_reasons": {}/'
altered 'an extra reason' 's/{"no evidence": 1}/{"no evidence": 1, "other": 0}/'
altered 'no evidence profile' 's|"evidence_profile": "makoto-linear/4"|"evidence_profile": ""|'
altered 'no translation' 's/"translation": "direct"/"translation": null/'
altered 'a translation of an open goal' 's/"translation": null/"translation": "direct"/'
altered 'a profile of an open goal' 's|"evidence_profile": null|"evidence_profile": "makoto-linear/4"|'
altered 'a blank reason' 's/"open_reason": "no evidence"/"open_reason": " "/'
altered 'a goal without a digest' 's/"goal_digest": "a", "replayed": true/"replayed": true/'
altered 'a closed goal with a reason' 's/"open_reason": null/"open_reason": "none"/'
altered 'a cut report' '$d'
altered 'text after the report' '$s/$/ x/'
altered 'a list' '1s/^/[/'
altered 'a wrong byte' "s/no evidence/no$(printf '\377')evidence/g"
grep -q 'utf-8' err || fail 'a wrong byte: another refusal'
rm e/coverage.json
want 1 '' 'no report' report
{ goal 'peer::run#s1.assert.1' proved; goal 'config::read#s1.assert.1' proved assert a - -; } \
    | coverage iroha_p2p "$known" makoto-linear/4 | sed 's/"replayed": false\(.*\)"open_reason": "-"/"replayed": true\1"open_reason": null/' > e/coverage.json
want 1 '' 'a replayed goal without details' report --require-complete
cp good e/coverage.json

# The packages of an export
manifest=e/iroha_p2p/Kamotsu.toml
cp "$manifest" saved
for change in 's/name = "iroha_p2p"/name = "peer"/' 's|\.\./iroha_config|../config|' '/^\[dependencies\]/,$d' \
    's/makoto = "0.2.0"/makoto = "0.1.0"/' '/proof_profile/d' '/modules/d' 's/^\[package\]/[package/'; do
    sed "$change" saved > "$manifest"
    want 1 '' "a manifest after $change" report
done
cp saved "$manifest"
cp f/sources.toml saved
edit f/sources.toml '/iroha_p2p/d'
want 1 'Expected a host migration, found iroha_p2p' 'a package that is no trial' report
cp saved f/sources.toml
edit f/sources.toml "s/iroha_config = \"a\"/iroha_config = \"$(printf '\377')\"/"
want 1 'Unreadable TOML' 'a wrong byte in the list of trials' report
mv saved f/sources.toml
cp "$manifest" saved
edit "$manifest" "s/makoto = \"0.2.0\"/&\nnote = \"$(printf '\377')\"/"
want 1 'unreadable TOML' 'a wrong byte in a manifest' report
cp saved "$manifest"
intact 'changed manifests'

# ---- An earlier report
{ goal closed 'no evidence'; goal changed 'no evidence'; goal retired 'no evidence'; } | coverage iroha_p2p old makoto-linear/4 > before
{ goal closed proved; goal changed proved assert b; goal new 'no evidence'; } | coverage iroha_p2p "$known" makoto-linear/4 > e/coverage.json
want 0 '2 shared IDs, 1 changed classes or goal digests, 1 new IDs, 1 retired IDs' 'shared goals' report --previous before
want 0 '1 unchanged goals closed, 1 previously open IDs replayed with a changed class or digest' 'closed goals' report --previous before
want 0 '1 retired while open, 1 new open IDs, 0 reopened' 'retired goals' report --previous before
sed '/translation_counts/d;/open_reasons/d;s/"translation": [^,]*, "evidence_profile": [^,]*, //' before > older
want 0 '1 retired while open' 'an earlier report without details' report --previous older
sed 's/"no evidence": 3/"no evidence": 2/' before > wrong
want 1 '' 'an earlier report with wrong details' report --previous wrong
{ goal closed proved; goal changed proved; } | coverage iroha_p2p old makoto-linear/4 > before
{ goal closed 'no evidence'; goal changed proved; } | coverage iroha_p2p "$known" makoto-linear/4 > e/coverage.json
want 1 'reopened' 'a goal that is open again' report --previous before
{ goal gained 'no evidence'; goal reopened proved; goal retired 'no evidence'; goal pending 'no evidence'; } \
    | coverage iroha_p2p old makoto-linear/4 > before
{ goal gained proved bounds b; goal new 'no evidence' assert b; goal pending 'no evidence' assert b; goal reopened 'no evidence' assert b; } \
    | coverage iroha_p2p "$known" makoto-linear/4 > e/coverage.json
want 1 'reopened' 'changes with a goal that is open again' report --previous before --open-changes changes
{
    printf 'id\tprevious\tprevious_class\tprevious_digest\tcurrent\tcurrent_class\tcurrent_digest\n'
    printf 'gained\topen\tassert\ta\treplayed\tbounds\tb\n'
    printf 'new\tabsent\t\t\topen\tassert\tb\n'
    printf 'reopened\treplayed\tassert\ta\topen\tassert\tb\n'
    printf 'retired\topen\tassert\ta\tabsent\t\t\n'
} | cmp - changes || fail 'wrong changes'
cp e/coverage.json before
want 1 'File exists' 'changes in an existing file' report --previous before --open-changes changes
want 0 '0 reopened' 'the same report twice' report --previous before --open-changes same
[ "$(wc -l < same)" -eq 1 ] || fail 'changes between equal reports'

# ---- Goals that several trials share
for name in iroha iroha_config other; do package "$name" "$name"; done
of() {
    known_tree=$(tree "$1" "$1")
    coverage "$1" "$known_tree" makoto-linear/4 > "$1/coverage.json"
}
{ goal mod::same 'no evidence'; goal mod::changed 'no evidence'; goal mod::different_class 'no evidence'; goal mod::proved proved; } | of iroha
{ goal mod::same 'no evidence'; goal mod::changed 'no evidence'; goal mod::different_class 'no evidence' bounds; goal mod::proved 'no evidence'; } | of iroha_config
{ goal mod::same 'no evidence'; goal mod::changed 'no evidence' assert b; goal mod::different_class 'no evidence'; goal mod::proved 'no evidence'; } | of other
shared() { "$trials" report f iroha --shared-with iroha_config --shared-with other "$@"; }
want 0 'Across iroha, iroha_config, other found 2 common open IDs with matching classes, 1 with identical goal digests' 'shared goals' shared
want 0 'Shared modules mod (2)' 'their modules' shared
want 1 '4 open obligation IDs' 'strict mode over all trials' shared --require-complete
want 1 'Duplicate package iroha' 'one trial twice' shared --shared-with iroha

# ---- Closed tests
cp good e/coverage.json
want 1 'Expected makoto-linear/5' 'closed tests of a plain trial' report --closed-tests
edit "$manifest" 's|makoto-linear/4|makoto-linear/5|'
closed=$(tree e iroha_p2p)
[ "$closed" != "$known" ] || fail 'the profile is not in the digest'
modular='"modular_goal_digest": "sha256:'$(printf '2%.0s' $(seq 64))'"'
one=sha256:$(printf '1%.0s' $(seq 64))
{
    goal 'peer::run#s1.assert.1' proved assert "$one" closed_test makoto-linear/5 ", $modular, \"test_reduction\": {\"steps\": 12, \"visits\": 1}"
    goal 'config::read#s1.assert.1' 'no evidence'
} > goals
coverage iroha_p2p "$closed" makoto-linear/5 < goals > good
cp good e/coverage.json
want 1 'Expected makoto-linear/4' 'a closed trial without the option' report
want 0 '1 profiled test assertions, 1 replayed by closed test reduction (0 with zero visits)' 'a closed test' report --closed-tests
want 1 '1 open' 'strict mode of a closed trial' report --closed-tests --require-complete
want 1 'Expected makoto-linear/4' 'the goals of a closed trial' "$trials" goals f e
want 0 "$one" 'the goals of a closed trial with the option' "$trials" goals f e --closed-tests
# altered_test NAME EXPRESSION TEXT
altered_test() {
    sed "$2" good > e/coverage.json
    if cmp -s good e/coverage.json; then fail "$1: no change"; fi
    want 1 '' "$1" report --closed-tests
    ! grep -q 'Source tree mismatch' err || fail "$1: another refusal"
}
altered_test 'the plain profile' 's|"profile": "makoto-linear/5",$|"profile": "makoto-linear/4",|'
altered_test 'no modular goal' "s/, $modular//"
altered_test 'a modular goal that is null' 's/"modular_goal_digest": "[^"]*"/"modular_goal_digest": null/'
altered_test 'the same modular goal' "s/\"modular_goal_digest\": \"[^\"]*\"/\"modular_goal_digest\": \"$one\"/"
altered_test 'a wrong modular goal' 's/"modular_goal_digest": "[^"]*"/"modular_goal_digest": "wrong"/'
altered_test 'another class' 's/"class": "assert", "goal_digest": "sha/"class": "postcondition", "goal_digest": "sha/'
altered_test 'the plain evidence' 's|"evidence_profile": "makoto-linear/5"|"evidence_profile": "makoto-linear/4"|'
altered_test 'no reduction' 's/"test_reduction": {[^}]*}/"test_reduction": null/'
for counts in '"steps": 1' '"steps": true, "visits": 1' '"steps": 12, "visits": -1' '"steps": 12, "visits": 12' \
    '"steps": 100000001, "visits": 0' '"steps": 0, "visits": 0' '"steps": 18446744073709551616, "visits": 1' \
    '"steps": 12, "visits": 1, "more": 1' '"steps": 12, "visits": 1.0'; do
    altered_test "a reduction with $counts" "s/\"steps\": 12, \"visits\": 1/$counts/"
done
altered_test 'a reduction of a direct proof' 's/closed_test/direct/g'
altered_test 'closed evidence of a direct proof' 's/closed_test/direct/g;s/, "test_reduction": {[^}]*}//'
for limit in '"steps": 100000000, "visits": 0' '"steps": 1, "visits": 0'; do
    sed "s/\"steps\": 12, \"visits\": 1/$limit/" good > e/coverage.json
    want 0 '(1 with zero visits)' "a reduction with $limit" report --closed-tests
done
for profile in makoto-linear/4 makoto-linear/4-closed-constructor/1; do
    sed "s/closed_test/direct/g;s/, \"test_reduction\": {[^}]*}//;s|\"evidence_profile\": \"makoto-linear/5\"|\"evidence_profile\": \"$profile\"|" \
        good > e/coverage.json
    want 0 '0 replayed by closed test reduction' "a direct proof under $profile" report --closed-tests
done
cp good e/coverage.json
edit "$manifest" 's|makoto-linear/5|makoto-linear/6|'
want 1 'explicit 0.2.0 trial profile' 'an unknown profile' report --closed-tests
edit "$manifest" 's|makoto-linear/6|makoto-linear/4|'

# ---- Baselines
want 0 '' 'the reviewed baselines' "$trials" baselines "$here"
# baseline FILE DIGEST_ROWS MEMBERS  DIGEST_ROWS are ID<tab>CLASS lines.
baseline() { printf '{"ordered_ids_and_classes": "%s", %s}\n' "$(printf '%b' "$2" | sum)" "$3" > "f/diagnostics/$1"; }
# check BASELINE LINES [OPTION]  The answer of inspect.sh is given.
check() {
    rm -f gaps rows
    printf '%b' "$2" > lines
    if [ "$export" = iroha_p2p ]; then printf '%b' "$outcomes" >> lines; fi
    "$trials" check f "$export" "$1" lines gaps rows ${3:+"$3"}
}
first='config::read#s1.assert.1' second='config::read#s2.assert.1'
export=iroha_config
edit iroha_config/iroha_config/Kamotsu.toml 's/"iroha_config"\]/"config"]/'
rows="$first\tassert\n$second\tassert\n"
baseline configuration.json "$rows" "\"open_assertions\": [\"$second\"], \"unpaired\": [\"config::read\"], \"public_functions\": 1, \"tests\": 1, \"examples\": 2"
title='iroha_config\t2 goals\t1 public functions\n'
cases='all cases\t1 tests\t2 examples\t42 steps\t3 checks held\n'
gap='O0913\tmissing\tconfig::read\n'
place="open goal\t$second\tfunction\tsrc/iroha_config.mkt:2:1\n"
{ goal "$first" proved; goal "$second" 'no evidence'; } | of iroha_config
want 3 'proof profile makoto-linear/4' 'an allowed gap' check configuration "$title$place$gap$cases"
[ "$(cat gaps)" = 'iroha_config O0913 missing for 1 functions' ] || fail 'wrong gaps'
printf 'iroha_config\troot\tfunction\tsrc/iroha_config.mkt:2:1\tassert\t%s\ta\tno evidence\n' "$second" | cmp - rows || fail 'wrong rows'
printf '%b' "$title$gap$cases" > printed
echo 'iroha_config proof profile makoto-linear/4' | cat printed - | cmp - out || fail 'the open goals are printed'
want 3 '' 'all baselines' check all "$title$place$gap$cases"
want 3 '' 'no baseline' check none "$title$place"
want 1 'public function count' 'another function count' check configuration "iroha_config\t2 goals\t0 public functions\n$place$cases"
want 1 'specification gap' 'another gap' check configuration "$title${place}O0914\tmissing\tpeer::run\n$cases"
want 1 'specification gap' 'another kind of gap' check configuration "$title${place}O0914\topen\tconfig::read\n$cases"
want 1 'case counts' 'no case counts' check configuration "$title$place$gap"
want 1 'case counts' 'case counts twice' check configuration "$title$place$gap$cases$cases"
want 1 'case counts' 'other case counts' check configuration "$title${place}all cases\t2 tests\t2 examples\n"
want 1 'does not cover' 'a baseline of other programs' check boundaries "$title$place$cases"
want 1 'does not cover' 'an unknown baseline' check missing "$title$place$cases"
want 1 'strengthened /4 sources' 'plain sources' check contracts "$title$place$cases"
want 1 'Wrong diagnostic inventory' 'another program' check configuration "iroha\t2 goals\t1 public functions\n$place$cases"
want 1 'Wrong diagnostic inventory' 'another number of goals' check configuration "iroha_config\t3 goals\t1 public functions\n$place$cases"
want 1 'Wrong diagnostic inventory' 'no answer' check configuration ''
want 1 'Wrong diagnostic inventory' 'a carriage return' check configuration "$title$place$gap${cases%\\n}\r\n"
want 1 'Wrong diagnostic inventory' 'a control character' check configuration "$title${place}O09\003513\tmissing\tconfig::read\n$cases"
want 1 'Wrong diagnostic inventory' 'a wrong byte' check configuration "$title${place}O0913\tmissing\tconfig::re\0377d\n$cases"
want 1 'Wrong open goal inventory' 'a missing place' check none "$title"
want 1 'Wrong open goal inventory' 'a place twice' check none "$title$place$place"
want 1 'Wrong open goal inventory' 'the place of a proved goal' check none "$title${place}open goal\t$first\tfunction\tgenerated\n"
want 1 'Wrong open goal inventory' 'a place without its kind' check none "${title}open goal\t$second\tfunction\n"
{ goal "$first" proved; goal "$second" proved; } | of iroha_config
want 0 '' 'an improvement' check configuration "$title$cases"
{ goal "$first" 'no evidence'; goal "$second" proved; } | of iroha_config
want 1 "New open trial goal $first" 'a traded gap' check configuration "${title}open goal\t$first\tfunction\tgenerated\n$cases"
{ goal "$second" proved; goal "$first" proved; } | of iroha_config
want 1 'IDs and classes' 'another order' check configuration "$title$cases"
{ goal "$first" proved bounds; goal "$second" proved; } | of iroha_config
want 1 'IDs and classes' 'another class' check configuration "$title$cases"
goal "$first" proved | of iroha_config
want 1 'IDs and classes' 'a missing goal' check configuration "iroha_config\t1 goals\t1 public functions\n$cases"

# Strengthened sources have one baseline.
{ goal "$first" proved; goal "$second" proved; } | of iroha_config
strong() {
    printf '{"iroha_config": {"strengthened": "%s", "total": %s, "ordered_ids_and_classes": "%s", "open_goals": [], "unpaired": [], "public_functions": 1, "tests": 1, "examples": 2}}\n' \
        "$1" "$2" "$(printf '%b' "$rows" | sum)" > f/contracts/inventory.json
}
strong "$(tree iroha_config iroha_config)" 2
{ goal "$first" proved; goal "$second" proved; } | of iroha_config
want 0 '' 'strengthened sources' check contracts "$title$cases"
want 0 '' 'strengthened sources with every baseline' check all "$title$cases"
want 1 'specification gap' 'a gap of strengthened sources' check all "$title$gap$cases"
{ goal "$first" proved; goal "$second" 'no evidence'; } | of iroha_config
want 1 'New open trial goal' 'an open goal of strengthened sources' check all "$title$place$cases"
strong "$(tree iroha_config iroha_config)" 3
{ goal "$first" proved; goal "$second" proved; } | of iroha_config
want 1 'Changed obligation count' 'another count of strengthened sources' check contracts "$title$cases"
echo '[' > f/contracts/inventory.json
want 1 '' 'unreadable contracts' check all "$title$cases"
echo '{}' > f/contracts/inventory.json

# A linked program has a baseline for some modules and one for the rest.
export=iroha_p2p
package iroha_p2p iroha_p2p
outcomes='all outcomes\t2 examples\t1 compared\t9 steps\t4 checks held\n'
one='shared::one#s1.assert.1' two='other::two#s5.assert.1' three='other::three#s8.assert.1'
for scope in records consensus streams-iroha_p2p boundaries-iroha_p2p interfaces-iroha_p2p; do
    baseline "$scope.json" '' "\"modules\": [\"none_${scope%%-*}\"], \"open_goals\": [], \"unpaired\": []"
done
baseline shared-iroha_p2p.json "$one\tassert\n" "\"modules\": [\"shared\"], \"open_assertions\": [\"$one\"], \"unpaired\": [\"shared::one\"]"
rest="$one\tassert\n$two\tassert\n$three\tassert\n"
linked() { baseline linked-iroha_p2p.json "$rest" "\"open_goals\": [$1], \"unpaired\": [\"other::two\"], \"public_functions\": 3$2"; }
linked "\"$two\"" ''
title='iroha_p2p\t3 goals\t3 public functions\n'
gaps_of='O0913\tmissing\tshared::one\nO0914\tmissing\tother::two\n'
places="open goal\t$one\ttest\tgenerated\nopen goal\t$two\ttest\tgenerated\n"
{ goal "$one" 'no evidence'; goal "$two" 'no evidence'; goal "$three" proved; } | of iroha_p2p
want 3 '' 'a linked program' check all "$title$places$gaps_of"
want 3 '' 'one of its scopes' check shared "$title$places$gaps_of"
want 1 'specification gap' 'a gap outside the scopes' check all "$title$places${gaps_of}O0913\tmissing\tother::three\n"
want 3 '' 'the scope alone does not see it' check shared "$title$places${gaps_of}O0913\tmissing\tother::three\n"
want 1 'public function count' 'another count of a linked program' check all "iroha_p2p\t3 goals\t2 public functions\n$places"
linked "\"$one\", \"$two\"" ''
want 1 'Use the module baseline' 'an exception in two baselines' check all "$title$places$gaps_of"
linked "\"$two\"" ', "modules": ["shared"]'
want 1 'must cover every module' 'a rest with modules' check all "$title$places$gaps_of"
linked "\"$two\"" ''
{ goal "$one" 'no evidence'; goal "$two" proved; goal "$three" proved; } | of iroha_p2p
want 3 '' 'an improved linked program' check all "${title}open goal\t$one\ttest\tgenerated\n"
{ goal "$one" 'no evidence'; goal "$two" proved; goal "$three" 'no evidence'; } | of iroha_p2p
want 1 'New open trial goal' 'an open goal outside the scopes' check all "${title}open goal\t$one\ttest\tgenerated\nopen goal\t$three\ttest\tgenerated\n"
{ goal "$three" proved; goal "$two" proved; goal "$one" proved; } | of iroha_p2p
want 1 'IDs and classes' 'another order of a linked program' check all "$title"

# A scope has whole modules. keyed_schema_client is not keyed_schema.
key='keyed_schema::reopen#s1.assert.1'
baseline records.json "$key\tassert\n" '"modules": ["keyed_schema"], "open_assertions": [], "unpaired": []'
title='iroha_p2p\t2 goals\t1 public functions\n'
client='O0913\tmissing\tkeyed_schema_client::read\n'
{ goal "$key" proved; goal keyed_schema_client::read 'no evidence'; } | of iroha_p2p
places='open goal\tkeyed_schema_client::read\ttest\tgenerated\n'
want 3 '' 'a gap of a similar module' check records "$title$places$client"
want 1 'specification gap' 'a missing contract in the module' check records "$title$places${client}O0913\tmissing\tkeyed_schema::reopen\n"
want 1 'specification gap' 'an open example in the module' check records "$title$places${client}O0914\topen\tkeyed_schema::reopen\n"
goal keyed_schema_client::read proved | of iroha_p2p
want 1 'IDs and classes' 'no goal of the module' check records 'iroha_p2p\t1 goals\t1 public functions\n'
{ goal "$key" 'no evidence'; goal keyed_schema_client::read proved; } | of iroha_p2p
want 1 'New open trial goal' 'an open goal of the module' check records "${title}open goal\t$key\ttest\tgenerated\n"

# Each allowed gap belongs to its module, and each postcondition counts.
roster='sumeragi::read_roster#s47.invariant_preserved.3' wire='qc_wire::test#s1.assert.1'
baseline consensus.json "$roster\tinvariant_preserved\n$wire\tassert\n" "\"modules\": [\"qc_wire\", \"sumeragi\"], \"open_assertions\": [\"$wire\"], \"unpaired\": [\"qc_wire::verify\"]"
allowed='O0913\tmissing\tqc_wire::verify\nO0914\tmissing\tsumeragi_client::verify\n'
{ goal "$roster" proved invariant_preserved; goal "$wire" 'no evidence'; } | of iroha_p2p
want 3 '' 'gaps in their modules' check consensus "${title}open goal\t$wire\ttest\tgenerated\n$allowed"
want 1 'specification gap' 'a gap in the other module' check consensus "${title}open goal\t$wire\ttest\tgenerated\n${allowed}O0914\tmissing\tsumeragi::verify\n"
{ goal "$roster" 'no evidence' invariant_preserved; goal "$wire" 'no evidence'; } | of iroha_p2p
want 1 'New open trial goal' 'an open invariant' check consensus "${title}open goal\t$roster\ttest\tgenerated\nopen goal\t$wire\ttest\tgenerated\n$allowed"
a='hex::encode#s2.postcondition.1' b='hex::encode#s2.postcondition.2'
baseline streams-iroha_p2p.json "$a\tpostcondition\n$b\tpostcondition\n" "\"modules\": [\"hex\"], \"open_goals\": [\"$a\"], \"unpaired\": []"
{ goal "$a" 'no evidence' postcondition; goal "$b" proved postcondition; } | of iroha_p2p
want 3 '' 'one open postcondition' check streams "${title}open goal\t$a\ttest\tgenerated\n"
{ goal "$a" proved postcondition; goal "$b" 'no evidence' postcondition; } | of iroha_p2p
want 1 'New open trial goal' 'the other postcondition' check streams "${title}open goal\t$b\ttest\tgenerated\n"
export=other
goal other::f proved | of other
want 1 'Unknown trial other' 'a trial without baselines' check all 'other\t1 goals\t1 public functions\n'

# The reviewed files, each with one mistake
mkdir -p g
# mistake FILE EXPRESSION TEXT
mistake() {
    rm -rf g/diagnostics
    mkdir g/diagnostics
    cp "$here"/diagnostics/*.json g/diagnostics/
    sed "$2" "$here/diagnostics/$1" > "g/diagnostics/$1"
    if cmp -s "$here/diagnostics/$1" "g/diagnostics/$1"; then fail "$1: no change"; fi
    want 1 "$3" "$1 after $2" "$trials" baselines g
}
mistake records.json 's/"unpaired": \[\]/"unpaired": ["compact_record::read"]/' 'has no pair of examples'
mistake records.json 's/"unpaired": \[\]/"unpaired": ["elsewhere::read"]/' 'in no module'
mistake linked-iroha.json 's/"unpaired": \[\]/"unpaired": ["compact_record::read"]/' 'Use the module baseline'
mistake linked-iroha_p2p.json 's/"ordered_ids_and_classes": "./"ordered_ids_and_classes": "/' 'Expected a digest'
mistake configuration.json 's/"tests": [0-9]*/"tests": "98"/' 'counts of the program'

# ---- check.sh with a given answer of inspect.sh
printf '#!/bin/sh\nif [ "$4" = --check-paths ]; then echo "paths of ${2##*/}"; exit; fi\ncat > "%s/given"\necho "$@" > "%s/words"\ncat "%s/answer"\n' \
    "$tmp" "$tmp" "$tmp" > f/diagnostics/inspect.sh
script() { sh f/diagnostics/check.sh "$trials" f "$@"; }
export=iroha_config
title='iroha_config\t2 goals\t1 public functions\n'
{ goal "$first" proved; goal "$second" 'no evidence'; } | of iroha_config
printf '%b' "$title$place$gap$cases" > answer
want 0 'iroha_config O0913 missing for 1 functions' 'the script' script iroha_config --config-regressions --open-goals table
printf '%b%s\n' "$title$gap$cases" 'iroha_config proof profile makoto-linear/4
paths of iroha_config
iroha_config O0913 missing for 1 functions' | cmp - out || fail 'the script: wrong output'
{
    printf 'trial\tscope\tkind\tlocation\tclass\tid\tgoal_digest\topen_reason\n'
    printf 'iroha_config\troot\tfunction\tsrc/iroha_config.mkt:2:1\tassert\t%s\ta\tno evidence\n' "$second"
} | cmp - table || fail 'the script: wrong rows'
printf '%s\tassert\ta\tproved\n%s\tassert\ta\topen\n' "$first" "$second" | cmp - given || fail 'the script: wrong goals'
grep -q ' iroha_config --open-goals --run$' words || fail 'the script: wrong options'
want 1 'Open source goals or specification requirements in iroha_config' 'the strict script' script iroha_config --open-goals table --require-complete
want 0 'paths of iroha_config' 'only the paths' script iroha_config --check-paths
want 2 'does not measure proof coverage' 'the paths with a baseline' script iroha_config --check-paths --all-regressions
want 2 'does not measure proof coverage' 'the paths in strict mode' script --check-paths iroha_config --require-complete
want 2 'usage' 'two baselines' script iroha_config --all-regressions --config-regressions
want 2 'usage' 'no export' script --all-regressions
want 2 'usage' 'an unknown option' script iroha_config --some
rm table
want 1 'does not cover' 'a refusal in the script' script iroha_config --record-regressions --open-goals table
[ ! -e table ] || fail 'a refusal wrote rows'
printf 'iroha_p2p\t2 goals\t1 public functions\n' > answer
want 1 'examples of iroha_p2p did not run' 'missing outcomes' script iroha_p2p
grep -q ' iroha_p2p --outcomes$' words || fail 'the script: missing --outcomes'
printf '%b' "$outcomes" >> answer
want 0 'all outcomes' 'linked examples' script iroha_p2p
printf 'echo "no tools" >&2\nexit 1\n' > f/diagnostics/inspect.sh
want 1 'no tools' 'a failed inspection' script iroha_config --all-regressions

# ---- Markdown
rm -rf "trial #1" checks
mkdir checks
package 'trial #1' iroha codec
package 'trial #1' codec
header='trial\tscope\tkind\tlocation\tclass\tid\tgoal_digest\topen_reason\n'
r1='iroha\troot\tfunction\tsrc/codec.mkt:2:1\tprecondition\tiroha::f#s1.precondition.1\tfirst\tno evidence\n'
r2='iroha\tdependency\ttest\tsrc/codec.mkt:1:1\tassert\tcodec::f#s1.assert.1\tsecond\tno evidence\n'
r3='iroha\tdependency\tspec\tgenerated\tspec_wf\tcodec::g#d.spec_wf.1\tthird\tno evidence\n'
linked_goals() {
    goal 'iroha::f#s1.precondition.1' 'no evidence' precondition first
    goal 'codec::f#s1.assert.1' 'no evidence' assert second
    goal 'codec::g#d.spec_wf.1' 'no evidence' spec_wf third
}
sources=$(tree 'trial #1' iroha)
linked_goals | coverage iroha "$sources" makoto-linear/4 > 'trial #1/coverage.json'
remaining() {
    printf '%b' "$1" > table
    shift
    sh f/diagnostics/remaining.sh "$trials" --open-goals table --output checks/report.md "$@"
}
# page TEXT NAME  TEXT is a line of the page
page() { grep -qxF -- "$1" checks/report.md || { cat checks/report.md >&2; fail "$2: expected $1"; }; count=$((count + 1)); }
want 0 '' 'a page' remaining "$header$r1$r2$r3" 'trial #1'
page '| iroha | 3 | 1 | 1 | 2 | 1 |' 'the counts'
page '| [codec/src/codec.mkt](../trial%20%231/codec/src/codec.mkt#L2) | 1 | 1 | 1 precondition | iroha::f |' 'a place in another module'
page '| [codec/src/codec.mkt](../trial%20%231/codec/src/codec.mkt#L1) | 1 | 1 | 1 assert | codec::f |' 'a place in a test'
page '| generated | 1 | 1 | 1 spec_wf | codec::g |' 'a generated goal'
page 'Proof profile `makoto-linear/4`' 'the profile'
printf 'iroha\troot\tfunction\t"src/codec.mkt:2:1"\tprecondition\tiroha::f#s1.precondition.1\tfirst\tno evidence' > quoted
cp checks/report.md saved
want 0 '' 'a quoted field' remaining "$header$(cat quoted)\n$r2${r3%\\n}" 'trial #1'
cmp saved checks/report.md || fail 'a quoted field changes the page'
rm checks/report.md
no_page() { want 1 "$1" "$2" remaining "$3" 'trial #1'; [ ! -e checks/report.md ] || fail "$2: a page was written"; }
no_page 'Wrong open goal' 'another order' "$header$r3$r2$r1"
no_page 'Missing open goal' 'a missing row' "$header$r1$r2"
no_page 'Extra open goal' 'more rows' "$header$r1$r2$r3$r1$r2$r3"
no_page 'Extra open goal' 'an empty row' "$header$r1$r2$r3\n"
no_page 'TSV header' 'no header' "$r1$r2$r3"
no_page 'TSV header' 'another header' "trial\t$header$r1$r2$r3"
no_page 'Wrong open goal' 'an open quote' "$header\"$r1$r2$r3"
no_page 'Wrong open goal' 'text after a quote' "$header\"iroha\"x${r1#iroha}$r2$r3"
no_page 'Wrong open goal' 'a row with one more field' "$header${r1%\\n}\tmore\n$r2$r3"
column=1
while [ "$column" -le 8 ]; do
    changed=$(printf '%b' "$r1" | awk -F '\t' -v n="$column" 'BEGIN { OFS = "\t" } { $n = "changed"; print }')
    printf '%b%s\n%b' "$header" "$changed" "$r2$r3" > changed_table
    want 1 '' "a changed column $column" sh f/diagnostics/remaining.sh "$trials" --open-goals changed_table --output checks/report.md 'trial #1'
    column=$((column + 1))
done
for location in ../codec/src/codec.mkt:1:1 'src/../src/codec.mkt:1:1' 'src/*.mkt:1:1' /src/codec.mkt:1:1 src/missing.mkt:1:1 \
    src/codec.mkt:0:1 src/codec.mkt:3:1 src/codec.mkt:2:3 src/codec.mkt:01:1 src/codec.mkt:1 src/codec.mkt :1:1 1:1 ''; do
    no_page 'location' "the place $location" "${header}iroha\troot\tfunction\t$location\tprecondition\tiroha::f#s1.precondition.1\tfirst\tno evidence\n$r2$r3"
done
want 0 '' 'the last column' remaining "${header}iroha\troot\tfunction\tsrc/codec.mkt:2:2\tprecondition\tiroha::f#s1.precondition.1\tfirst\tno evidence\n$r2$r3" 'trial #1'
rm checks/report.md
want 1 'Expected makoto-linear/5' 'a plain trial as closed' remaining "$header$r1$r2$r3" 'trial #1' --closed-tests
want 1 'Duplicate trial iroha' 'one export twice' remaining "$header$r1$r2$r3$r1$r2$r3" 'trial #1' 'trial #1'
want 2 'usage' 'a page without exports' remaining "$header"
want 2 'usage' 'a page without its rows' sh f/diagnostics/remaining.sh "$trials" --output checks/report.md 'trial #1'
ln -s elsewhere checks/link
want 2 'symbolic link' 'a page behind a link' sh f/diagnostics/remaining.sh "$trials" --open-goals table --output checks/link 'trial #1'

# A source that is not the exported file
source='trial #1/codec/src/codec.mkt'
cp "$source" saved
printf 'changed' > "$source"
no_page 'Source tree mismatch' 'a changed source' "$header$r1$r2$r3"
mv saved elsewhere.mkt
rm "$source"
ln -s "$tmp/elsewhere.mkt" "$source"
no_page 'cannot read' 'a source behind a link' "$header$r1$r2$r3"
rm "$source"
cp elsewhere.mkt "$source"
mv 'trial #1/codec/src' real-src
ln -s "$tmp/real-src" 'trial #1/codec/src'
no_page 'indirect source path' 'a directory behind a link' "$header$r1$r2$r3"
rm 'trial #1/codec/src'
mv real-src 'trial #1/codec/src'

# Closed tests, and a trial without open goals
edit 'trial #1/iroha/Kamotsu.toml' 's|makoto-linear/4|makoto-linear/5|'
sources=$(tree 'trial #1' iroha)
linked_goals | coverage iroha "$sources" makoto-linear/5 > 'trial #1/coverage.json'
want 0 '' 'a closed trial' remaining "$header$r1$r2$r3" --closed-tests 'trial #1'
page 'Proof profile `makoto-linear/5`' 'the closed profile'
edit 'trial #1/iroha/Kamotsu.toml' 's|makoto-linear/5|makoto-linear/4|'
sources=$(tree 'trial #1' iroha)
goal 'iroha::f#s1.precondition.1' proved | coverage iroha "$sources" makoto-linear/4 > 'trial #1/coverage.json'
want 0 '' 'a complete trial' remaining "$header" 'trial #1'
page '| iroha | 0 | 0 | 0 | 0 | 0 |' 'a complete trial'
[ "$(grep -c '^None\.$' checks/report.md)" -eq 2 ] || fail 'a complete trial: wrong tables'

# Three trials share goals.
row() { printf '%s\troot\t%s\tgenerated\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" "$5" "$6"; }
for name in iroha iroha_config iroha_p2p; do
    edit "$name/$name/Kamotsu.toml" 's/modules = .*/modules = ["m"]/'
done
goal m::all limit assert same | of iroha_config
{ goal m::pair limit assert same; goal m::all limit assert same; goal m::client 'a | b\n<unknown>' assert same; goal m::same limit assert same; } | of iroha
{ goal m::all limit assert new; goal m::same limit assert same; goal m::pair other bounds same; } | of iroha_p2p
{
    printf '%b' "$header"
    row iroha_config test assert m::all same limit
    row iroha test assert m::pair same limit
    row iroha test assert m::all same limit
    printf 'iroha\troot\ttest\tgenerated\tassert\tm::client\tsame\t"a | b\n<unknown>"\n'
    row iroha test assert m::same same limit
    row iroha_p2p test assert m::all new limit
    row iroha_p2p test assert m::same same limit
    row iroha_p2p test bounds m::pair same other
} > shared_table
want 0 '' 'three trials' sh f/diagnostics/remaining.sh "$trials" --open-goals shared_table --output checks/report.md iroha_config iroha iroha_p2p
sed -n '/^## Kinds of/,/^## iroha_config/p' checks/report.md > tables
cat > expected <<'TABLES'
## Kinds of proof obligations

| Classes recorded for an ID | Distinct open IDs |
| --- | ---: |
| assert | 3 |
| assert, bounds | 1 |

## Open IDs across programs

The 8 open entries contain **4 distinct IDs**. Each ID counts once in the row for exactly the programs where it remains open. A shared ID can refer to different goals in each program.

| Open in | Distinct IDs | Different classes or digests | Different reasons |
| --- | ---: | ---: | ---: |
| iroha_config, iroha, iroha_p2p | 1 | 1 | 0 |
| iroha, iroha_p2p | 2 | 1 | 1 |
| iroha | 1 | 0 | 0 |

## Why proofs remain open

| Recorded reason | iroha_config | iroha | iroha_p2p |
| --- | ---: | ---: | ---: |
| limit | 1 | 3 | 2 |
| a &#124; b &lt;unknown&gt; | 0 | 1 | 0 |
| other | 0 | 0 | 1 |

## iroha_config
TABLES
cmp expected tables || { diff expected tables >&2; fail 'three trials: wrong tables'; }

# Two goals of one test count as one test.
{ goal 'm::a#s1.assert.1' limit; goal 'm::a#s2.overflow.1' limit overflow; goal 'm::b#s1.assert.1' limit; } | of iroha
{
    printf '%b' "$header"
    row iroha test assert 'm::a#s1.assert.1' a limit
    row iroha test overflow 'm::a#s2.overflow.1' a limit
    row iroha test assert 'm::b#s1.assert.1' a limit
} > shared_table
want 0 '' 'two goals of one test' sh f/diagnostics/remaining.sh "$trials" --open-goals shared_table --output checks/report.md iroha
page '| iroha | 3 | 3 | 2 | 0 | 0 |' 'two goals of one test'
page '| generated | 3 | 2 | 2 assert, 1 overflow | m::a |' 'their classes'
echo "The host trials program passed $count cases"
