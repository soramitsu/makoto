#!/bin/sh
# Seal the replays on the repaired runtime, the mixed helper proofs and the
# pending word.
#
# --out builds and runs everything here, except the executions of
# runtime_replay.sh, whose result files are read from --runs. --archive
# checks a sealed folder. It computes the helper cases, their expected
# values, the Lean table and the source scans again and runs neither the C
# programs nor Lean.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: runtime_replay_packet.sh --evidence DIR'
    echo '       (--archive DIR | --out DIR --gmp DIR --lean-bin DIR --runs DIR)'
}
# shellcheck source=runtime_host.sh
. "$here/runtime_host.sh"
for word in "$@"; do
    case $word in --help|-h) usage; finished=yes; exit 0 ;; esac
done
opt_evidence='' opt_gmp='' opt_lean_bin='' opt_runs='' opt_out='' opt_archive=''
host_options 'evidence gmp lean-bin runs out archive' '' evidence "$@"
for value in "$opt_gmp" "$opt_lean_bin" "$opt_runs"; do
    if [ -n "$value" ] && [ -n "$opt_out" ]; then continue; fi
    [ -z "$value$opt_out" ] || proof_die 'use --gmp, --lean-bin and --runs with --out'
done
data=$work/data
plan=$runtime_plans/mixed.json
replay=$here/runtime_runs/replay.json
evidence=$opt_evidence

# The issued report predates the migration. Check present sources separately.
readers=0aab0da2118ade4b86caeb9cb071d4e5b1181f3368deca14c6b3fde58f30f489
take "$here/runtime_evidence/readers.json" "$work/readers.json" 1048576 "$readers"
proof_call "$work/sources" runtime_evidence readers "$work/readers.json" "$here"

runtime_model "$evidence"
candidate=$(sha "$repaired")
same "$candidate" "$(proof_value "$runtime_plans/repair.json" /pins/sail.c)" ||
    proof_die 'different candidate runtime'
runtime_unpack "$evidence/qualification-semantics-20261222/ir/armv9.ll.gz" 367001600 "$work/armv9.ll"
[ "$(sha "$work/armv9.ll")" = 8d91f21c8503f47c95eb1362e513fc6ac81464ada3f5f2ee127107d496e8ef9d ] ||
    proof_die 'model listing'
runtime_text "$work/calls" calls "$plan" "$work/armv9.ll"
rm "$work/armv9.ll"

for name in $(jq -r '.modules[]' "$plan"); do take "$here/$name.lean" "$data/$name.lean" 1048576; done
cat "$data/RuntimeMixedModel.lean" "$data/RuntimeMixedMore.lean" >"$work/quoted.lean"
runtime_text "$work/transcribed" transcribed "$plan" "$work/quoted.lean" "$repaired"
runtime_text "$work/before" transcribed "$plan" "$work/quoted.lean" "$stage/lib/sail.c"
cmp -s "$work/transcribed" "$work/before" || proof_die 'helper changed by the repair'
runtime_text "$work/contracts" contracts "$plan" "$work/quoted.lean"
echo 'shared cells in the generated calls'
proof_call "$work/aliases" runtime_sites aliases "$stage/armv9.c"
proof_split "$work/aliases" "$work/shared" "$work/alias_controls"
[ "$(jq '[.helpers[].excluded]|add' "$work/shared")" = 0 ] || proof_die 'call outside a theorem'

# reject WHAT REASON ARGUMENT...: an edited input that the step has to refuse.
reject() {
    what=$1
    message=$2
    shift 2
    proof_reader runtime_sources
    if "$reader" "$@" >"$work/tmp/accepted" 2>"$work/reason"; then proof_die "control accepted $what"; fi
    case $(cat "$work/reason") in
        "$message"*) ;;
        *) proof_die "control $what failed elsewhere: $(cat "$work/reason")" ;;
    esac
    jq -nc --arg what "$what" --arg message "$message" '[$what,$message]' >>"$work/rejected"
}
sed 's/  mpz_xor(/  mpz_ior(/' "$repaired" >"$work/changed.c"
[ "$(diff "$repaired" "$work/changed.c" | grep -c '^>')" = 1 ] || proof_die "expected 1 of '  mpz_xor('"
reject 'other runtime source' 'transcribed text differs' transcribed "$plan" "$work/quoted.lean" "$work/changed.c"
sed 's/mpz_combit(/mpz_other(/' "$work/quoted.lean" >"$work/changed.lean"
[ "$(diff "$work/quoted.lean" "$work/changed.lean" | grep -c '^>')" = 2 ] || proof_die "expected 2 of 'mpz_combit('"
reject 'unlisted GMP function' 'GMP functions' contracts "$plan" "$work/changed.lean"

for name in valid outside table; do proof_call "$work/$name" runtime_mixed "$name"; done

# compiled OUT SAIL INPUT: the helper test on one runtime. The program is
# linked once for each folder.
compiled() {
    exe=$work/links/$2/trial
    [ -x "$exe" ] || exe=$(runtime_link "$work/links/$2" "$here/runtime_mixed.c" "$3") || exit 1
    code=0
    # shellcheck disable=SC2002
    cat "$4" | (cd "$work/links/$2" && ulimit -t 600 && exec "$exe") >"$1" 2>"$work/tmp/diagnostic" || code=$?
    if [ "$code" != 0 ] || [ -s "$work/tmp/diagnostic" ]; then
        proof_die "helper test exit $code $(head -c 200 "$work/tmp/diagnostic")"
    fi
    [ "$(($(wc -l <"$1")))" = "$(($(wc -l <"$4")))" ] || proof_die 'helper output rows'
}

helpers() {
    compiled "$work/mixed.txt" mixed "$repaired" "$work/valid"
    proof_call "$work/tmp/checked" runtime_mixed check "$work/mixed.txt"
    compiled "$work/tmp/again" original "$stage/lib/sail.c" "$work/valid"
    cmp -s "$work/tmp/again" "$work/mixed.txt" || proof_die 'the two runtimes differ on a mixed helper'
    compiled "$work/outside.txt" mixed "$repaired" "$work/outside"
    compiled "$work/tmp/again" original "$stage/lib/sail.c" "$work/outside"
    cmp -s "$work/tmp/again" "$work/outside.txt" || proof_die 'the two runtimes differ outside the preconditions'
    runtime_text "$work/tmp/names" names "$plan" wrong
    : >"$work/noticed"
    while read -r name; do
        runtime_text "$work/tmp/wrong.c" wrong "$plan" "$name" "$repaired"
        ! cmp -s "$work/tmp/wrong.c" "$repaired" || proof_die "inactive wrong body $name"
        folder=wrong-$(printf %s "$name" | tr ' ' -)
        compiled "$work/tmp/wrong" "$folder" "$work/tmp/wrong.c" "$work/valid"
        proof_call "$work/tmp/noticed" runtime_mixed noticed "$work/tmp/wrong"
        same "$(jq -c keys "$work/tmp/noticed")" "$(jq -c --arg k "$name" '.wrong[]|select(.[0]==$k)[3]' "$plan")" ||
            proof_die "wrong body $name noticed by $(jq -c keys "$work/tmp/noticed")"
        jq -c --arg k "$name" '{($k):.}' "$work/tmp/noticed" >>"$work/noticed"
        rm -r "${work:?}/links/$folder"
    done <"$work/tmp/names"
    jq -cs add "$work/noticed" >"$work/wrong"
    runtime_text "$work/probe.c" probe "$plan" "$here/runtime_mixed_probe.c"
    runtime_text "$work/tmp/program.c" program "$work/harness" "$here/mops_observer/choices.c.in" "$work/probe.c"
    runtime_text "$work/tmp/probed.c" instrument "$plan" "$repaired" "$work/probe.c"
    exe=$(runtime_link "$work/links/probe" "$work/tmp/program.c" "$work/tmp/probed.c") || exit 1
    runtime_run "$data/probe.txt" "$exe" 16000
}

pending() {
    folder=$work/pending
    mkdir "$folder" "$folder/input-original" "$folder/input-candidate"
    cp "$stage/armv9.c" "$folder/model"
    cp "$stage/armv9.o" "$folder/"
    cp "$here/joint_build/main.c" "$folder/"
    proof_call "$folder/header" mops_observer driver "$here/mops_observer/driver.c.in" "$work/tmp/abi" "$stage/armv9.c"
    cp "$stage"/lib/* "$folder/input-original/"
    cp "$stage"/lib/* "$folder/input-candidate/"
    cp "$repaired" "$folder/input-candidate/sail.c"
    proof_reader runtime_evidence
    sh "$here/runtime_evidence/run.sh" "$reader" "$folder" "$(CDPATH='' cd -- "$opt_gmp" && pwd -P)" \
        "$evidence/qualification-sail-20261221/inputs/new/arm-v9.4-a/src" >"$work/stopped" || exit 1
    [ -s "$work/stopped" ] || proof_die 'no answer about the pending word'
}

# Each edit has to fail first within the theorem that it names. A changed
# definition is compiled before the module that uses it.
controls() {
    lean=$(CDPATH='' cd -- "$opt_lean_bin" && pwd -P)
    base=$work/mutants/base
    mkdir -p "$base"
    for name in $(jq -r '.modules[]' "$plan"); do
        cp "$data/$name.lean" "$base/"
        runtime_lean "$base" '' "$name"
        [ "$code" = 0 ] || proof_die "unedited module $name"
    done
    number=0
    total=$(jq '.edits|length' "$plan")
    while [ "$number" -lt "$total" ]; do
        folder=$work/mutants/$number
        mkdir "$folder"
        file=$(proof_value "$plan" "/edits/$number/0")
        target=RuntimeMixedProof
        [ "$file" != RuntimeMixedMore ] || target=$file
        runtime_text "$folder/$file.lean" edited "$plan" "$number" "$data/$file.lean"
        if [ "$file" != "$target" ]; then
            runtime_lean "$folder" "$base" "$file"
            [ "$code" = 0 ] || proof_die "edited definition does not compile $(head -c 300 "$folder/$file.log")"
            cp "$data/$target.lean" "$folder/"
        fi
        runtime_lean "$folder" "$base" "$target"
        runtime_rejected "$plan" "$number" "$folder" "$target"
        rm -r "$folder"
        number=$((number+1))
    done
    rm -r "$work/mutants"
}

proof_call "$work/tmp/files" runtime_runs files "$replay"
mkdir "$work/runs"
if [ -n "$opt_out" ]; then
    joint_verify policy "$evidence/armv9-policy-20261222" "$stage"
    runtime_harness "$work/harness"
    echo 'pending word'
    pending
    echo 'mixed helpers'
    helpers
    compiled "$work/table.txt" mixed "$repaired" "$work/table"
    echo 'Lean controls'
    controls
    jq -nacS --slurpfile pending "$work/stopped" --slurpfile wrong "$work/wrong" \
        '{pending:$pending[0],wrong:$wrong[0]}' >"$data/native.json"
    runs=$opt_runs
else
    for name in mixed outside table; do
        take "$opt_archive/$name.txt.gz" "$work/tmp/packed" 16777216
        runtime_unpack "$work/tmp/packed" 268435456 "$work/$name.txt"
    done
    take "$opt_archive/probe.txt" "$data/probe.txt" 1048576
    take "$opt_archive/native.json" "$work/tmp/native.json" 1048576
    proof_archive compact "$work/tmp/native.json" >"$data/native.json" ||
        proof_die 'bad input native.json'
    runs=$opt_archive
fi
while read -r name file; do take "$runs/$file" "$work/runs/$file" 1048576; done <"$work/tmp/files"

proof_call "$work/tmp/checked" runtime_mixed check "$work/mixed.txt"
proof_call "$data/RuntimeMixedRows.lean" runtime_mixed lean "$here/runtime_mixed/RuntimeMixedRows.lean.in" \
    "$work/table.txt" "$work/outside.txt"
jq -acS .pending "$data/native.json" >"$work/pending.json"
proof_call "$work/tmp/settled" runtime_evidence settle "$work/pending.json"
same "$(jq -cS '.wrong|map_values(keys)' "$data/native.json")" \
    "$(jq -cS '[.wrong[]|{key:.[0],value:.[3]}]|from_entries' "$plan")" || proof_die 'wrong runtime bodies'
runtime_text "$work/probed" counted "$plan" 16000 "$data/probe.txt"
[ "$(jq '[.calls[].outside]|add' "$work/probed")" = 0 ] || proof_die 'operand outside a precondition'
proof_call "$work/executions" runtime_runs executions "$replay" "$work/runs"

jq -nacS --slurpfile source "$work/rejected" --slurpfile aliases "$work/alias_controls" --slurpfile plan "$plan" \
    '{source:$source,aliases:$aliases[0],lean:[$plan[0].edits[]|[.[0],.[4],.[1],.[2],.[3]]]}' \
    >"$data/controls.json"
for name in mixed outside table; do runtime_pack "$work/$name.txt" "$data/$name.txt.gz"; done
cp "$work/runs"/* "$data/"
original=$(sha "$stage/lib/sail.c")
jq -nacS --slurpfile policy "$(joint_profile policy)" --arg original "$original" \
    --arg candidate "$candidate" --slurpfile transcriptions "$work/transcribed" \
    --slurpfile contracts "$work/contracts" --slurpfile shared "$work/shared" --slurpfile calls "$work/calls" \
    --slurpfile probe "$work/probed" --argjson helpers "$(($(wc -l <"$work/valid")))" \
    --argjson outside "$(($(wc -l <"$work/outside")))" --argjson rows "$(($(wc -l <"$work/table")))" \
    --slurpfile executions "$work/executions" --slurpfile replay "$replay" --slurpfile sources "$work/sources" '
    {model:$policy[0].model,object:$policy[0].object,originalRuntime:$original,candidateRuntime:$candidate,
    transcriptions:$transcriptions[0],contracts:$contracts[0],shared:$shared[0],calls:$calls[0],probe:$probe[0],
    helperCases:$helpers,outsideCases:$outside,leanRows:$rows,seed:20261222,executions:$executions[0],
    notRepeated:$replay[0].notRepeated,sources:$sources[0],
    status:"candidate runtime, not the qualified runtime"}' >"$work/report"
jq '{imports,negative:.false}' "$plan" >"$work/seal.json"
pin=$(proof_value "$replay" /report)
seal_report "$pin" "$work/report" "$work/seal.json" 1 ''
finished=yes
