# Timing in native code only chooses among functions that Lean has compared:
# the report is the same as without it. The times differ in each run, so the
# choice is checked here.
. "$here/lib-state.sh"
with_lean
command -v clang > /dev/null || skip 'because this host has no clang'
switches source
the_same_state() { # FILE PREFIX
    states "$1" << END
$2proof.assumptions 0
$2equivalence.domain "all"
$2equivalence.mode "lean-full-state"
$2equivalence.method "core-lean-full-state-v1"
$2equivalence.status "proved"
$2equivalence.mutable_parameters[0] 0
$2equivalence.lean.protocol "lean4-leanchecker-v1"
$2equivalence.lean.theorem "MakotoProof.equivalent"
END
    must test "$(PREFIX=".$2equivalence.mutable_parameters[" awk 'index($0, ENVIRON["PREFIX"]) == 1' "$1" | wc -l | tr -d ' ')" = 1
    must test "$(PREFIX=".$2equivalence.lean.source_digest \"sha256:" awk 'index($0, ENVIRON["PREFIX"]) == 1 && length($NF) == 73' "$1" | wc -l | tr -d ' ')" = 1
}
# A member of a file, and all members below a path without the path.
value() { PLACE=".$2 " awk 'index($0, ENVIRON["PLACE"]) == 1 { print substr($0, length(ENVIRON["PLACE"]) + 1) }' "$1"; }
below() { PLACE=".$2" awk 'index($0, ENVIRON["PLACE"]) == 1 { print substr($0, length(ENVIRON["PLACE"]) + 1) }' "$1"; }
learn source --compare all lean-full-state ../plain
proved
# shellcheck disable=SC2086
learn source --compare all lean-full-state ../tuned $native
proved
must cmp plain/learn.json tuned/learn.json
note 'the report with timing is the one without'
flat tuned/learn.json > report
the_same_state report ''
flat tuned/latency.json > latency
states latency << 'END'
selection "native"
selection_rule.method "native-paired-v2"
selection_rule.tie_rows 0
attempts[0].settings[0] 0
attempts[0].settings[1] 0
END
must test -n "$(below report output_sources)"
below report output_sources > one
below latency output_sources | must cmp - one
selected=$(value latency selected_attempt)
must test "$(value latency 'selection_rule.contenders[0]')" = "$selected"
must test "$(below latency "attempts[$selected].confirmation.runs[" | sed 's/\].*//' | sort -u | wc -l | tr -d ' ')" = 9
must test -n "$(value latency 'attempts[0].native.candidate_artifact')"
must test "$(value latency "attempts[$selected].confirmation.teacher_artifact")" = "$(value latency 'attempts[0].native.candidate_artifact')"
note 'the choice is confirmed against the first function'
rm tuned/latency.json
replay tuned --equivalence lean-full-state
proved

# shellcheck disable=SC2086
learn source --synthesize all lean-full-state ../made $native
proved
flat made/synthesis.json > search
states search << 'END'
selection "native"
END
winner=$(value search selected_attempt)
must test "$(value search "attempts[$winner].accepted")" = true
flat made/learn.json > report
below search "attempts[$winner].report" | must cmp - report
good=0 observed=0 attempt=0
while [ -n "$(value search "attempts[$attempt].accepted")" ]; do
    if [ "$(value search "attempts[$attempt].accepted")" = true ]; then
        good=$((good+1))
        the_same_state search "attempts[$attempt].report."
        must test "$(value search "attempts[$attempt].report.equivalence.candidate_digest")" = "$(value search "attempts[$attempt].candidate_digest")"
        below search "attempts[$attempt].report.output_sources" > one
        must test -s one
        below search "attempts[$attempt].output_sources" | must cmp - one
        must test -n "$(below search "attempts[$attempt].native.runs[")"
    else
        must test -z "$(below search "attempts[$attempt].native")$(below search "attempts[$attempt].confirmation")"
        [ "$(value search "attempts[$attempt].family")" != '"observed-updates"' ] || observed=1
    fi
    attempt=$((attempt+1))
done
must test $good -gt 1
must test $observed = 1
note 'each accepted function has its proof, and one that only fits the rows is refused before any timing'
rm made/synthesis.json
replay made --equivalence lean-full-state
proved
ELAN_HOME=$absent
replay made --equivalence lean-full-state
refuses
