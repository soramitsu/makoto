#!/bin/sh
# Build and test the separately pinned update_fbits candidate of the C
# runtime, and audit the other fixed-width helpers.
#
# --out compiles the complete model twice, repeats the bit, exception and
# reset trials, runs the helper tests and the operand probe and replays the
# Lean proofs with their controls. --archive runs no compiler and no
# compiled program. It derives the patches, call-site bounds, control-flow
# table and symbol dependencies again and reads the recorded output.
#
# The packages named below own each edit and comparison.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: runtime_repair.sh --evidence DIR (--archive DIR | --out DIR --gmp DIR --lean-bin DIR)'
}
# shellcheck source=runtime_host.sh
. "$here/runtime_host.sh"
for word in "$@"; do
    case $word in --help|-h) usage; finished=yes; exit 0 ;; esac
done
opt_evidence='' opt_gmp='' opt_lean_bin='' opt_out='' opt_archive=''
host_options 'evidence gmp lean-bin out archive' '' evidence "$@"
for value in "$opt_gmp" "$opt_lean_bin"; do
    if [ -n "$value" ] && [ -n "$opt_out" ]; then continue; fi
    [ -z "$value$opt_out" ] || proof_die 'use --gmp and --lean-bin with --out'
done
data=$work/data
plan=$runtime_plans/repair.json
listed=$here/semantics_extract/plan.json
evidence=$opt_evidence
semantics=$evidence/qualification-semantics-20261222
original=$stage/lib/sail.c
proposed=$work/proposed.c
links=$work/links
walked=$work/listings
mkdir "$links" "$walked"

# Compare with the recorded identity. Every difference is collected and the
# run fails after the last one.
: >"$work/drift"
pinned() {
    got=$(sha "$2")
    want=$(proof_value "$plan" "/pins/$1")
    [ "$got" = "$want" ] ||
        jq -n --arg name "$1" --arg got "$got" '{($name):$got}' >>"$work/drift"
}

# The recorded artifacts on the original runtime are read and not written.
originals() {
    jq -r '.originals|to_entries[]|.value+" "+.key' "$plan" >"$work/tmp/list"
    while read -r want name; do
        [ -f "$evidence/$name" ] && [ "$(sha "$evidence/$name")" = "$want" ] || proof_die "$1"
    done <"$work/tmp/list"
}

unified() { diff -u -L a/lib/sail.c -L b/lib/sail.c "$1" "$2" >"$3" || [ "$?" = 1 ] || exit 1; }

compile() { /usr/bin/clang -I "$include" -O0 -DHAVE_SETCONFIG -w -S -emit-llvm "$1" -o "$2"; }

# Only sail.c.ll may differ from the recorded listings.
listing() {
    folder=$work/listing
    mkdir "$folder"
    cp "$stage"/lib/* "$folder/"
    cp "$repaired" "$folder/sail.c"
    for file in "$folder"/*.c; do
        name=${file##*/}
        (cd "$folder" && compile "$name" "$name.ll") || proof_die "listing $name"
        [ "$name" = sail.c ] || cmp -s "$file.ll" "$walked/$name.ll" || proof_die 'unrelated listing changed'
    done
    mv "$folder/sail.c.ll" "$work/sail.c.ll"
}

# model FOLDER SOURCE compiles a complete model beside the headers of the
# candidate.
model() {
    mkdir "$1"
    cp "$2" "$1/armv9.c"
    cp "$stage"/lib/*.h "$1/"
    (cd "$1" && /usr/bin/clang -I "$include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) ||
        proof_die 'model compilation failed'
}

# The model with the other permitted choice, and the reset driver with its
# expected states. The check of the choice archive derives both again from
# the packet and compares every byte.
choices() {
    sh "$here/integrated_proof.sh" --run-memory --packet "$evidence/qualification-sail-20261221" \
        --arm "$evidence/qualification-dispatch-20261221/arm64" --choices "$evidence/qualification-integrated-20261222" \
        --archive "$semantics/choices" >"$work/tmp/checked" || exit 1
    [ -s "$work/tmp/checked" ] || proof_die 'no answer about the policy choices'
    proof_call "$work/tmp/choice" overlap_choices edit "$stage/rules.json" "$stage/armv9.c"
    proof_split "$work/tmp/choice" "$work/tmp/edit" "$work/variant.c"
    same "$(sha "$work/variant.c")" "$(proof_value "$here/memory_receipt/profile.json" /variant)" ||
        proof_die 'policy edit drift'
    take "$semantics/choices/trial.c" "$work/harness" 1048576
    take "$semantics/choices/observations.json" "$work/observations" 1048576
}

builds() {
    echo 'two complete builds'
    for name in one two; do
        model "$work/$name" "$stage/armv9.c"
        cmp -s "$work/$name/armv9.o" "$stage/armv9.o" || proof_die 'object changed with the runtime'
        rm -r "${work:?}/${name:?}"
        runtime_link "$links/$name" "$here/joint_build/main.c" "$repaired" >/dev/null || exit 1
    done
    cmp -s "$links/one/trial" "$links/two/trial" || proof_die 'candidate link is not reproducible'
    sha "$links/one/trial" >"$work/executable"
    runtime_link "$links/before" "$here/joint_build/main.c" "$original" >/dev/null || exit 1
    same "$(sha "$links/before/trial")" "$(joint_pin policy executable)" || proof_die 'original link control'
    for name in one before; do
        "$links/$name/trial" --help </dev/null >"$work/tmp/help" 2>&1 || proof_die 'emulator interface'
        [ "$(sha "$work/tmp/help")" = 88431e70b862a9aaffd1c31726f77d98427abca07b5a87a5df403d7dee7413c0 ] ||
            proof_die 'emulator interface'
    done
}

# expected OUTPUT POINTER REASON compares with the qualified bit cases.
expected() {
    proof_value "$listed" "$2" >"$work/tmp/want"
    cmp -s "$1" "$work/tmp/want" || proof_die "$3"
}

# reset NAME links the reset driver and runs every recorded choice.
reset() {
    program=$(runtime_link "$links/reset-$1" "$work/harness" "$repaired") || exit 1
    jq -c --arg k "$1" '.[$k]' "$work/observations" >"$work/tmp/samples"
    proof_call "$work/tmp/words" overlap_choices trials "$work/tmp/samples"
    : >"$work/tmp/replies"
    jq -r '.[]' "$work/tmp/words" >"$work/tmp/list"
    while read -r choice; do
        (cd "${program%/*}" && exec "$program" "$choice") </dev/null >"$work/tmp/stdout" 2>"$work/tmp/stderr" ||
            proof_die 'native trial failed'
        runtime_frame "$work/tmp/stdout" >>"$work/tmp/replies"
        runtime_frame "$work/tmp/stderr" >>"$work/tmp/replies"
    done <"$work/tmp/list"
    proof_call "$work/tmp/accepted" memory_receipt resets "$here/memory_receipt/profile.json" "$work/tmp/words" \
        "$work/tmp/replies"
    sha "$program" >"$work/reset-$1"
}

trials() {
    echo 'bit, exception and reset trials'
    program=$(runtime_link "$links/bits0" "$here/semantics_bits.c" "$original")
    runtime_run "$work/tmp/bits" "$program"
    expected "$work/tmp/bits" /bits/original 'original bit cases'
    program=$(runtime_link "$links/bits1" "$here/semantics_bits.c" "$repaired")
    runtime_run "$work/tmp/bits" "$program"
    expected "$work/tmp/bits" /bits/candidate 'candidate bit cases'
    proof_call "$work/tags.c" semantics_records driver "$stage/armv9.c" "$walked/armv9.ll" \
        "$here/SemanticsABI.lean" "$here/semantics_abi.c"
    program=$(runtime_link "$links/tags" "$work/tags.c" "$repaired")
    runtime_run "$work/tmp/tags" "$program"
    [ "$(cat "$work/tmp/tags")" = 'tags 128' ] || proof_die 'exception round trip'
    (cd "$links/tags" && compile trial.c "$work/tags.ll") || proof_die 'exception listing'
    model "$work/alternate" "$work/variant.c"
    pin=$(proof_value "$here/memory_receipt/profile.json" /alternate_object)
    take "$work/alternate/armv9.o" "$work/alternate.o" 134217728 "$pin"
    reset policy
    runtime_object=$work/alternate.o
    reset alternate
    runtime_object=
}

helpers() {
    echo 'helper trials'
    : >"$work/helpers"
    jq -r '.outside[][0]' "$plan" >"$work/outside"
    for name in original candidate proposed; do
        case $name in original) source=$original ;; candidate) source=$repaired ;; *) source=$proposed ;; esac
        plain=$(runtime_link "$links/helpers-$name" "$here/runtime_repair_helpers.c" "$source") || exit 1
        checked=$(runtime_link "$links/shift-$name" "$here/runtime_repair_helpers.c" "$source" -fsanitize=shift) ||
            exit 1
        runtime_run "$work/valid" "$plain" valid
        runtime_run "$work/tmp/again" "$checked" valid
        cmp -s "$work/valid" "$work/tmp/again" || proof_die 'diagnostic on defined operands'
        [ "$name" = original ] || [ "$(cat "$work/valid")" = 'valid 564295 0' ] ||
            proof_die "defined operands $name$(cat "$work/valid")"
        if [ "$name" = candidate ]; then
            runtime_run "$work/rows.txt" "$plain" rows
            runtime_run "$work/tmp/again" "$checked" rows
            cmp -s "$work/rows.txt" "$work/tmp/again" || proof_die 'diagnostic on table operands'
        fi
        : >"$work/cases"
        while read -r row; do
            runtime_run "$work/tmp/seen" "$plain" "$row"
            (cd "${checked%/*}" && exec "$checked" "$row") </dev/null >"$work/tmp/again" 2>"$work/tmp/notes" ||
                proof_die 'diagnostic changed the result'
            grep 'runtime error' "$work/tmp/notes" >"$work/tmp/note" || :
            cmp -s "$work/tmp/seen" "$work/tmp/again" && [ "$(($(wc -l <"$work/tmp/note")))" -lt 2 ] ||
                proof_die 'diagnostic changed the result'
            place=null
            if [ -s "$work/tmp/note" ]; then
                runtime_text "$work/tmp/place" place "$source" "$(cat "$work/tmp/note")"
                place=$(jq -nc --arg name "$(cat "$work/tmp/place")" '$name')
            fi
            jq -nc --arg row "$row" --rawfile seen "$work/tmp/seen" --argjson place "$place" \
                '{($row):[($seen|sub("\n+$";"")),$place]}' >>"$work/cases"
        done <"$work/outside"
        jq -cs --arg name "$name" --rawfile valid "$work/valid" '{($name):{outside:add,valid:$valid}}' \
            "$work/cases" >>"$work/helpers"
    done
    jq -cs add "$work/helpers" >"$work/helpers.json"
    # Only the clearing case differs between the original and the candidate.
    wrong=$(jq -r --slurpfile seen "$work/helpers.json" '
        def fail($kind;$got;$want): if $got==$want then empty else $kind+" operand "+.[0] end;
        first(.outside[]|.[0] as $k|
        fail("candidate";$seen[0].candidate.outside[$k];.[1:3]),
        fail("proposed";$seen[0].proposed.outside[$k];[.[3],null]),
        fail("original";$seen[0].original.outside[$k];if $k=="update-clear" then ["1",null] else .[1:3] end))//empty
        ' "$plan")
    [ -z "$wrong" ] || proof_die "$wrong"
}

mutants() {
    echo 'patch controls'
    : >"$work/mutants"
    while read -r name; do
        runtime_text "$work/tmp/wrong.c" wrong "$plan" "$name" "$repaired"
        ! cmp -s "$work/tmp/wrong.c" "$repaired" || proof_die 'mutated patch kept its identity'
        folder=$links/mutant-$(printf %s "$name" | tr ' ' -)
        program=$(runtime_link "$folder" "$here/semantics_bits.c" "$work/tmp/wrong.c")
        runtime_run "$work/tmp/fixed" "$program"
        want=$(jq --arg k "$name" '.wrong[]|select(.[0]==$k)[3]' "$plan")
        [ "$(tr '\n' ' ' <"$work/tmp/fixed" | cut -d' ' -f1-3)" = "fixed 512 $want" ] ||
            proof_die "mutated patch $name $(head -c 100 "$work/tmp/fixed")"
        jq -nc --arg name "$name" --argjson count "$want" '{($name):$count}' >>"$work/mutants"
    done <"$work/names"
    jq -cs add "$work/mutants" >"$work/mutants.json"
}

probe() {
    echo 'operand probe'
    runtime_text "$work/probe.c" probe "$plan" "$here/runtime_repair_probe.c"
    runtime_text "$work/tmp/program.c" program "$work/harness" "$here/mops_observer/choices.c.in" "$work/probe.c"
    runtime_text "$work/tmp/probed.c" instrument "$plan" "$repaired" "$work/probe.c"
    program=$(runtime_link "$links/probe" "$work/tmp/program.c" "$work/tmp/probed.c")
    runtime_run "$work/probe.txt" "$program" 16000
}

# Pinned inputs and the one edit.
runtime_model "$evidence"
unified "$original" "$repaired" "$data/update.patch"
take "$semantics/bits/update.patch" "$work/tmp/patch" 1048576
cmp -s "$work/tmp/patch" "$data/update.patch" || proof_die 'different recorded patch'
pinned sail.c "$repaired"
pinned update.patch "$data/update.patch"
runtime_text "$proposed" apply "$plan" proposal "$repaired"
pinned 'proposed sail.c' "$proposed"
unified "$repaired" "$proposed" "$data/proposal.patch"
pinned proposal.patch "$data/proposal.patch"
originals 'original artifacts'
set --
for name in $(jq -r '.modules[]' "$plan"); do
    take "$here/$name.lean" "$data/$name.lean" 1048576
    set -- "$@" "$data/$name.lean"
done
runtime_text "$work/quoted" repaired "$original" "$repaired" "$proposed" "$@"
runtime_text "$work/names" names "$plan" wrong

# Each edited source has to fail with the named message.
refused() { jq -nc --arg what "$1" --arg message "$2" '[$what,$message]' >>"$work/rejected"; }
message='transcribed text differs from the source of update_fbits'
while read -r name; do
    runtime_text "$work/tmp/wrong.c" wrong "$plan" "$name" "$repaired"
    proof_reader runtime_sources
    if "$reader" repaired "$original" "$work/tmp/wrong.c" "$proposed" "$@" >/dev/null 2>"$work/reason"; then
        proof_die "control accepted patch: $name"
    fi
    case $(cat "$work/reason") in
        "$message"*) refused "patch: $name" "$message" ;;
        *) proof_die "control patch: $name failed elsewhere: $(cat "$work/reason")" ;;
    esac
done <"$work/names"
if (runtime_repaired "$repaired" "$work/tmp/twice") 2>"$work/reason"; then
    proof_die 'control accepted patch applied twice'
fi
message='single bit primitive changed'
[ "$(cat "$work/reason")" = "$message" ] ||
    proof_die "control patch applied twice failed elsewhere: $(cat "$work/reason")"
refused 'patch applied twice' "$message"

echo 'call-site bounds'
sail=$evidence/qualification-sail-20261221/inputs/new/arm-v9.4-a/src
proof_call "$work/tmp/sites" runtime_sites "$stage/armv9.c" "$sail/v8_base.sail" "$sail/instrs64.sail" \
    "$sail/instrs32.sail"
proof_split "$work/tmp/sites" "$data/sites.json" "$work/site_controls"
jq -r '.modules|to_entries[]|.value+" "+.key' "$listed" >"$work/modules"
while read -r want name; do
    runtime_unpack "$semantics/ir/$name.gz" 367001600 "$walked/$name"
    [ "$(sha "$walked/$name")" = "$want" ] || proof_die "original listing $name"
done <"$work/modules"

if [ -n "$opt_out" ]; then
    include=$(CDPATH='' cd -- "$opt_gmp" && pwd -P)/include
    joint_verify policy "$evidence/armv9-policy-20261222" "$stage"
    choices
    listing
    builds
    trials
    helpers
    mutants
    probe
    rm -r "${links:?}"
    jq -nacS --arg executable "$(cat "$work/executable")" --arg policy "$(cat "$work/reset-policy")" \
        --arg alternate "$(cat "$work/reset-alternate")" --slurpfile helpers "$work/helpers.json" \
        --slurpfile mutants "$work/mutants.json" '{executable:$executable,resets:{policy:$policy,alternate:$alternate},
        helpers:$helpers[0],mutants:$mutants[0]}' >"$data/native.json"
else
    take "$opt_archive/sail.c.ll.gz" "$work/tmp/packed" 1048576
    runtime_unpack "$work/tmp/packed" 367001600 "$work/sail.c.ll"
    take "$opt_archive/tags.ll.gz" "$work/tmp/packed" 16777216
    runtime_unpack "$work/tmp/packed" 367001600 "$work/tags.ll"
    for name in rows.txt probe.txt; do take "$opt_archive/$name" "$work/$name" 1048576; done
    take "$opt_archive/native.json" "$work/tmp/native.json" 1048576
    proof_archive compact "$work/tmp/native.json" >"$data/native.json" ||
        proof_die 'bad input native.json'
fi
for name in sail.c.ll tags.ll rows.txt probe.txt; do pinned "$name" "$work/$name"; done
pinned native.json "$data/native.json"
runtime_text "$work/changed" compared "$walked/sail.c.ll" "$work/sail.c.ll" "$original" "$repaired"
cp "$work/sail.c.ll" "$walked/sail.c.ll"

echo 'control flow and pointer walks'
proof_call "$work/walk" semantics_extract flow extracted "$walked" "$work/flow.bin"
same "$(sha "$work/flow.bin")" "$(proof_value "$listed" /flow)" || proof_die 'different control flow table'
pin=$(proof_value "$listed" /reports/ir)
take "$semantics/ir/report.json" "$work/recorded" 1048576 "$pin"
jq -cS .runtime "$work/recorded" >"$work/tmp/want"
jq -cS .runtime "$work/walk" >"$work/runtime"
cmp -s "$work/tmp/want" "$work/runtime" || proof_die 'different runtime walk'
proof_call "$work/pointers.json" semantics_extract bits extracted "$walked" "$work/sites.json"
for name in pointers sites; do
    take "$semantics/bits/$name.json" "$work/tmp/want" 16777216
    cmp -s "$work/tmp/want" "$work/$name.json" || proof_die "different $name"
done

# The sources in which each recorded program names the entries of the model,
# and the entries that only the issued table names.
mkdir "$work/drivers"
jq -r '(.programs|to_entries[]|.key as $k|.value[]|$k+" "+.),(.static[]|"static "+.)' \
    "$runtime_plans/drivers.json" >"$work/tmp/programs"
while read -r name file; do cat "$here/$file" >>"$work/drivers/$name"; done <"$work/tmp/programs"
jq -r '.issued|to_entries[]|.key as $k|.value[]|$k+" "+.' "$runtime_plans/drivers.json" >"$work/tmp/issued"
while read -r name entry; do echo "$entry" >>"$work/drivers/$name"; done <"$work/tmp/issued"
set --
while read -r want name; do
    [ "$name" = armv9.ll ] || set -- "$@" "$walked/$name"
done <"$work/modules"
runtime_text "$data/dependencies.json" dependencies "$plan" "$work/drivers" "$walked/armv9.ll" "$work/tags.ll" "$@"
runtime_text "$data/calls.json" calls "$plan" "$walked/armv9.ll"
runtime_text "$work/tmp/settled" settled "$plan" "$data/calls.json" "$data/sites.json"
rm -r "${walked:?}"

runtime_text "$data/RuntimeRepairRows.lean" observed "$plan" "$runtime_plans/RuntimeRepairRows.lean.in" "$work/rows.txt"
# Lean has to reject each edited specification within its own theorem.
if [ -n "$opt_out" ]; then
    echo 'Lean controls'
    lean=$(CDPATH='' cd -- "$opt_lean_bin" && pwd -P)
    number=0
    total=$(jq '.edits|length' "$plan")
    while [ "$number" -lt "$total" ]; do
        folder=$work/control-$number
        mkdir "$folder"
        runtime_text "$folder/Mutant.lean" edited "$plan" "$number" "$data/RuntimeRepairFixed.lean"
        runtime_lean "$folder" '' Mutant
        runtime_rejected "$plan" "$number" "$folder" Mutant >/dev/null
        number=$((number+1))
    done
fi
[ ! -s "$work/drift" ] || proof_die "new identities $(jq -s --indent 1 add "$work/drift")"
jq -nacS --slurpfile text "$work/rejected" --slurpfile sites "$work/site_controls" --slurpfile plan "$plan" \
    '{static:($text+$sites[0]),lean:[$plan[0].edits[]|[.[4],.[1],.[2],.[3]]]}' >"$data/controls.json"
runtime_text "$work/probed" counted "$plan" 16000 "$work/probe.txt"
for name in rows.txt probe.txt; do cp "$work/$name" "$data/"; done
for name in sail.c.ll tags.ll; do runtime_pack "$work/$name" "$data/$name.gz"; done
for name in runtime_repair_helpers.c runtime_repair_probe.c; do take "$here/$name" "$data/$name" 1048576; done
candidate=$(sha "$repaired")
jq -nacS --slurpfile policy "$(joint_profile policy)" --slurpfile plan "$plan" --slurpfile native "$data/native.json" \
    --slurpfile listed "$listed" --arg candidate "$candidate" --slurpfile quoted "$work/quoted" \
    --slurpfile walk "$work/runtime" --slurpfile changed "$work/changed" --slurpfile probe "$work/probed" '
    $policy[0] as $p|{model:$p.model,object:$p.object,pins:$plan[0].pins,
    executable:{original:$p.executable,candidate:$native[0].executable},
    runtime:($p.runtime+{"sail.c":$candidate}),originalRuntime:$p.runtime,originals:$plan[0].originals,
    transcriptions:$quoted[0],flow:$listed[0].flow,runtimeWalk:$walk[0],changedFunctions:$changed[0],
    probe:$probe[0],status:"candidate, not the qualified runtime"}' >"$work/report"
jq '{imports,negative:.false}' "$plan" >"$work/seal.json"
executable=$(proof_value "$data/native.json" /executable)
seal_report 6e8ea8a2e252719466164373ad2c857844f819a6de0707c52a48876173468ab9 "$work/report" "$work/seal.json" 1 ''
originals 'original artifacts were modified'
echo "candidate runtime $candidate executable $executable"
finished=yes
