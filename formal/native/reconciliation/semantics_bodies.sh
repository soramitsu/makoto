#!/bin/sh
# Prove five complete instruction bodies from their pinned LLVM text.
#
# The image also holds the three SEVL decoders and every function they reach.
# semantics_threaded.sh checks the proofs about those. This run lowers all
# functions again, compiles the proofs with warnings as errors, checks them
# with leanchecker and requires altered bodies, altered Sail clauses and
# malformed text to fail. It also compares the Lean interpreter with compiled
# code on fixed and pseudorandom states of the bodies and decoders. That
# comparison is a test of the interpreter. It is not part of the proof.
#
# The functions options and readers assign variables by name.
# shellcheck disable=SC2154
set -eu
# Bash keeps set -e inside $( ) only in this mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: semantics_bodies.sh --semantics DIR --model FILE --sail DIR'
    echo '       (--out DIR --lean DIR [--cc FILE] | --archive DIR)'
}
# shellcheck source=semantics_host.sh
. "$here/semantics_host.sh"
proof_start
guard
options 'semantics model sail' 'lean cc out archive' '' "$@"
one_of out archive
case ${lean:+l}${out:+o} in l|o) proof_die 'use --lean with --out' ;; esac
prefix=$lean
readers semantics_images semantics_listing semantics_states semantics_controls semantics_records gzip_member
cases=$here/semantics_records/cases.json
pinned=$here/semantics_controls/plan.json
plan=$work/plan.json
proof=$work/proof
modules='TrajectoryRefl SemanticsPending SemanticsMachine SemanticsImage SemanticsBodies'
mkdir "$proof"

ask "$semantics_controls" plan "$pinned" >"$plan"
listings "$semantics" "$work/listings"
ask "$semantics_states" fields pinned "$model" >"$work/fields"
check "$semantics_states" clauses bodies "$plan" "$sail"
image pinned bodies "$work/listings" "$work/image.json"
proof_value "$work/image.json" /source >"$work/SemanticsImage.lean"
check "$semantics_states" layout bodies "$plan" "$work/image.json" "$work/fields"
echo 'Matched the LLVM bodies, C layout and Sail clauses.'
source_of() {
    if [ "$1" = SemanticsImage ]; then printf '%s\n' "$work/SemanticsImage.lean"
    else printf '%s\n' "$here/$1.lean"; fi
}

# The report on the modules in $work/sources and the transcripts of the
# audited ones in $work/transcripts.
report() {
    proof_validate "$work/audited" "$work/transcripts"
    # shellcheck disable=SC2086
    ask "$semantics_controls" digests "$work/sources" $modules >"$work/modules.json"
    proof_json "$work/image.json" /summary >"$work/summary.json"
    printf '%s\n' "$audited" >"$work/claims.json"
    jq '[.bodies.malformed, .bodies.changes, .bodies.proofs | length]' "$plan" >"$work/counts.json"
    joined modules "$work/modules.json" logs "$work/logs.json" claims "$work/claims.json" \
        summary "$work/summary.json" native "$work/native.json" controls "$work/counts.json" \
        driver "$work/driver.json" >"$work/report.json"
}
mkdir "$work/sources" "$work/audited" "$work/transcripts"
for name in $modules; do cp "$(source_of "$name")" "$work/sources/"; done
cp "$here/SemanticsMachine.lean" "$here/SemanticsBodies.lean" "$work/audited/"

if [ -n "$archive" ]; then
    old=$archive/report.json
    sized "$old" 1048576
    recorded=$(proof_value "$old" /driver) || exit 1
    authenticate bodies "$recorded"
    proof_json "$old" /logs >"$work/logs.json"
    proof_json "$old" /native >"$work/native.json"
    for name in SemanticsMachine SemanticsBodies; do
        proof_value "$old" "/logs/$name" >"$work/transcripts/$name.log"
    done
    report
    cmp -s "$work/report.json" "$old" || proof_die 'changed report'
    sized "$archive/SemanticsImage.lean" 1048576
    cmp -s "$archive/SemanticsImage.lean" "$work/SemanticsImage.lean" || proof_die 'changed image'
    # echo would hide a digest that cannot be computed.
    digest=$(sha256 "$old")
    echo "Matched $audited proof records $digest"
    finished=yes
    exit 0
fi

lean=$(absolute "$prefix")/bin
for name in $modules; do
    lean_good "$name" "$(source_of "$name")"
    cp "$proof/$name.log" "$work/transcripts/"
done
proof_validate "$work/audited" "$work/transcripts"
# shellcheck disable=SC2086
transcripts $modules >"$work/logs.json"
# shellcheck disable=SC2086
set -- $modules
echo "Compiled and kernel-checked $# modules."

# The test and the controls use the extracted functions, which lower to the
# same data.
mkdir "$work/small"
check "$semantics_listing" narrow bodies "$plan" "$work/image.json" "$work/listings/armv9.ll" \
    "$work/listings/sail.c.ll" "$work/listings/sail_failure.c.ll" "$work/small"
image extracted bodies "$work/small" "$work/packet"
proof_value "$work/packet" /source >"$work/again.lean"
cmp -s "$work/again.lean" "$work/SemanticsImage.lean" || proof_die 'extracted functions'

trial=$work/trial
mkdir "$trial"
cp "$work/small/armv9.ll" "$trial/bodies.ll"
cp "$work/small/sail.c.ll" "$work/small/sail_failure.c.ll" "$trial/"
ask "$semantics_states" program bodies "$plan" "$work/image.json" "$work/fields" \
    "$here/semantics_states/bodies.c.in" >"$trial/native.c"
(cd "$trial" && "$cc" -O0 -w native.c bodies.ll sail.c.ll sail_failure.c.ll -o native) || proof_die 'native bodies'
ask "$semantics_states" inputs bodies >"$trial/inputs"
code=0
# A stopped child would move the shared offset of a regular file back.
# shellcheck disable=SC2002
cat "$trial/inputs" | "$trial/native" >"$trial/native.out" 2>"$trial/native.err" || code=$?
[ "$code" = 0 ] || proof_die "native bodies $(exit_code "$code")"
# Each stop prints the source span that the Sail path model gives it.
check "$semantics_states" stops bodies "$trial/native.out" "$trial/native.err"
interpret bodies 300
# The C program prints the 32-bit result, which is zero in every case.
ask "$semantics_states" results bodies "$trial/inputs" "$trial/native.out" "$trial/lean.out" >"$work/native.json"
jq -r '"Matched compiled and interpreted code on \(.cases) states with \(.stops) stops."' "$work/native.json"

malformed bodies "$work/small"
total=$(rows bodies changes)
i=0
while [ "$i" -lt "$total" ]; do
    function=$(jq -r --argjson i "$i" '.bodies.changes[$i][0]' "$plan")
    theorem=$(jq -r --argjson i "$i" '.bodies.changes[$i][3] // ""' "$plan")
    alter bodies changes "$i" "$work/small"
    if [ -z "$theorem" ]; then
        if lower extracted bodies "$work/changed" "$work/packet"; then
            proof_die "reader accepted $(jq -r --argjson i "$i" '.bodies.changes[$i][2]' "$plan")"
        fi
        echo "Reader rejected a changed target in $function"
    else
        image extracted bodies "$work/changed" "$work/packet"
        proof_value "$work/packet" /source >"$work/changed.lean"
        lean_good SemanticsImage "$work/changed.lean"
        lean_build SemanticsBodies "$here/SemanticsBodies.lean"
        refused bodies SemanticsBodies "$theorem" "$proof/SemanticsBodies.lean"
        echo "Changed body rejected by $theorem"
    fi
    i=$((i+1))
done
lean_good SemanticsImage "$work/SemanticsImage.lean"
total=$(rows bodies proofs)
i=0
while [ "$i" -lt "$total" ]; do
    name=$(jq -r --argjson i "$i" '.bodies.proofs[$i][0]' "$plan")
    theorem=$(jq -r --argjson i "$i" '.bodies.proofs[$i][3]' "$plan")
    ask "$semantics_controls" statement "$pinned" bodies "$i" "$here/$name.lean" >"$work/changed.lean"
    lean_build "$name" "$work/changed.lean"
    refused bodies "$name" "$theorem" "$work/changed.lean"
    echo "Changed statement rejected by $theorem"
    i=$((i+1))
done
for name in SemanticsMachine SemanticsImage SemanticsBodies; do lean_good "$name" "$(source_of "$name")"; done

identify bodies
report
digest=$(sha256 "$work/report.json")
mkdir -p "$(dirname "$out")"
mkdir "$out"
cp "$work/report.json" "$work/SemanticsImage.lean" "$out/"
echo "Report $digest"
finished=yes
