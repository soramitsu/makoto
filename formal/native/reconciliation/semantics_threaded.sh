#!/bin/sh
# Check the heap-threaded refinement on top of the 293-module closure.
#
# --out recompiles the whole closure, compares its transcript with the
# recorded report and then checks the seven new modules. --closure accepts the
# compiled result of that step for repeated work on the new modules only. Such
# a run prints its result and writes no report.
#
# The functions options and readers assign variables by name.
# shellcheck disable=SC2154
set -eu
# Bash keeps set -e inside $( ) only in this mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: semantics_threaded.sh --bodies DIR (--archive DIR | --closure DIR --semantics DIR --lean-bin DIR'
    echo '       | --out DIR --semantics DIR --integrated DIR --packet DIR --arm DIR --lean-bin DIR [--jobs 1..10])'
}
# shellcheck source=semantics_host.sh
. "$here/semantics_host.sh"
proof_start
guard
options bodies 'semantics integrated packet arm lean-bin jobs out archive closure' '' "$@"
one_of out archive closure
at_most 10
lean=$lean_bin
[ -n "$archive" ] || { [ -n "$lean" ] && [ -n "$semantics" ]; } || proof_die 'missing --lean-bin or --semantics'
if [ -n "$out" ]; then
    [ -n "$integrated" ] || proof_die 'missing --integrated'
    [ -n "$packet" ] || proof_die 'missing --packet'
    [ -n "$arm" ] || proof_die 'missing --arm'
fi
readers semantics_controls semantics_records
cases=$here/semantics_records/cases.json
pinned=$here/semantics_controls/plan.json
plan=$work/plan.json
proof=$work/proof
reached=d5274ced48c5b8d48ee993d53de96ea3eedca73849db95003d6858895c828716
"$semantics_controls" plan "$pinned" >"$plan"
modules=$(jq -r '.threaded.modules[]' "$plan")
mkdir "$work/sources" "$work/transcripts"
for name in $modules; do cp "$here/$name.lean" "$work/sources/"; done

# The report on these modules and their transcripts.
report() {
    sized "$bodies/report.json" 1048576
    proof_validate "$work/sources" "$work/transcripts"
    # shellcheck disable=SC2086
    "$semantics_controls" digests "$work/sources" $modules >"$work/modules.json"
    printf '"%s"\n' "$reached" >"$work/parent.json"
    printf '"%s"\n' "$(sha256 "$bodies/report.json")" >"$work/bodies.json"
    printf '%s\n' "$audited" >"$work/claims.json"
    jq '[.threaded.proofs, .threaded.changes | length]' "$plan" >"$work/counts.json"
    joined parent "$work/parent.json" modules "$work/modules.json" logs "$work/logs.json" \
        claims "$work/claims.json" controls "$work/counts.json" bodies "$work/bodies.json" \
        driver "$work/driver.json" >"$work/report.json"
}

if [ -n "$archive" ]; then
    old=$archive/report.json
    sized "$old" 1048576
    recorded=$(proof_value "$old" /driver) || exit 1
    authenticate threaded "$recorded"
    for name in $modules; do proof_value "$old" "/logs/$name" >"$work/transcripts/$name.log"; done
    proof_archive modules "$work/transcripts" .log >"$work/logs.json"
    report
    cmp -s "$work/report.json" "$old" || proof_die 'changed report'
    echo "Matched $audited threaded proof records $(sha256 "$old")"
    finished=yes
    exit 0
fi

lean=$(absolute "$lean")
readers semantics_images semantics_listing gzip_member
if [ -n "$closure" ]; then
    compiled "$closure" "$proof"
else
    # Check the whole closure again. This refuses a changed transcript.
    sh "$here/semantics_link.sh" --recheck "$proof" --semantics "$semantics" --integrated "$integrated" \
        --packet "$packet" --arm "$arm" --lean-bin "$lean" --jobs "$jobs"
fi

# Compile the body proofs whose sources match the given report.
sized "$bodies/SemanticsImage.lean" 1048576
sized "$bodies/report.json" 1048576
names=$(jq -r '.threaded.bodies[]' "$plan")
for name in $names; do
    file=$here/$name.lean
    [ "$name" != SemanticsImage ] || file=$bodies/SemanticsImage.lean
    want=$(proof_value "$bodies/report.json" "/modules/$name") || exit 1
    [ "$(sha256 "$file")" = "$want" ] || proof_die "changed body module $name"
    lean_build "$name" "$file"
    [ "$status" = 0 ] || failed "$name" 2000
done
for name in $modules; do
    lean_good "$name" "$here/$name.lean"
    cp "$proof/$name.log" "$work/transcripts/"
done
# shellcheck disable=SC2086
transcripts $modules >"$work/logs.json"
identify threaded
report

total=$(rows threaded proofs)
i=0
while [ "$i" -lt "$total" ]; do
    row=$(jq -r --argjson i "$i" '.threaded.proofs[$i] | "\(.[0]) \(.[3])"' "$plan")
    name=${row%% *} theorem=${row#* }
    "$semantics_controls" statement "$pinned" threaded "$i" "$here/$name.lean" >"$proof/Changed.lean"
    lean_run lean -j1 Changed.lean
    "$semantics_controls" failure threaded Changed "$theorem" "$status" "$proof/Changed.lean" "$proof/run.log"
    echo "Rejected altered statement in $theorem"
    i=$((i+1))
done

# Change one compiled function and rebuild every proof up to the failure.
listings "$semantics" "$work/listings"
total=$(rows threaded changes)
i=0
while [ "$i" -lt "$total" ]; do
    row=$(jq -r --argjson i "$i" '.threaded.changes[$i] | "\(.[0]) \(.[3]) \(.[4])"' "$plan")
    function=${row%% *} theorem=${row##* }
    goal=${row#* }
    goal=${goal% *}
    alter threaded changes "$i" "$work/listings"
    image extracted bodies "$work/changed" "$work/packet"
    proof_value "$work/packet" /source >"$work/changed.lean"
    lean_build SemanticsImage "$work/changed.lean"
    previous=SemanticsImage
    for name in SemanticsBodies SemanticsBodyDuty SemanticsCondition "$goal"; do
        [ "$status" = 0 ] || failed "early failure in $previous" 1200
        lean_build "$name" "$here/$name.lean"
        previous=$name
        [ "$name" != "$goal" ] || break
    done
    "$semantics_controls" failure threaded "$goal" "$theorem" "$status" "$here/$goal.lean" "$proof/run.log"
    echo "Rejected altered $function in $theorem"
    i=$((i+1))
done

if [ -n "$out" ]; then
    mkdir -p "$(dirname "$out")"
    mkdir "$out"
    cp "$work/report.json" "$out/"
fi
echo "Checked $(jq '.threaded.modules | length' "$plan") new modules and rejected" \
    "$(jq '.threaded.proofs | length' "$plan") changed statements and" \
    "$(jq '.threaded.changes | length' "$plan") changed functions. $(sha256 "$work/report.json")"
finished=yes
