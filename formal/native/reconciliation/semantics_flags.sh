#!/bin/sh
# Prove the CFINV, AXFLAG, XAFLAG and SETPAN decoders from their LLVM text.
#
# This run lowers the five decoders and every function they reach, compiles
# the proofs with warnings as errors, checks them with leanchecker and requires
# altered functions, altered statements and malformed text to fail. It also
# compares the Lean interpreter with compiled code that uses the real GMP and
# the real allocator. That comparison is a test of the model. It is not part of
# the proof.
#
# --out first rebuilds the modules below InnerEntry and compares each
# transcript with the recorded report. --closure accepts their compiled form
# for repeated work on the new modules. Such a run writes no report.
#
# The functions options and readers assign variables by name.
# shellcheck disable=SC2154
set -eu
# Bash keeps set -e inside $( ) only in this mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: semantics_flags.sh --semantics DIR --integrated DIR --packet DIR --arm DIR'
    echo '       --model FILE --sail DIR --runtime DIR'
    echo '       (--archive DIR | (--out DIR | --closure DIR) --bodies DIR --gmp DIR --lean DIR'
    echo '       [--cc FILE] [--jobs 1..10])'
}
# shellcheck source=semantics_host.sh
. "$here/semantics_host.sh"
proof_start
guard
default_jobs=1
options 'semantics integrated packet arm model sail runtime' 'bodies gmp lean cc jobs out archive closure' '' "$@"
one_of out archive closure
at_most 10
prefix=$lean
# A recorded run holds a copy of the report of semantics_bodies.sh.
[ -z "$archive" ] || bodies=$archive/bodies
case ${archive:+a}${bodies:+b}${gmp:+g}${prefix:+l} in a*|bgl) ;; *) proof_die 'missing --bodies, --gmp or --lean' ;; esac
readers semantics_images semantics_listing semantics_states semantics_controls semantics_records gzip_member
cases=$here/semantics_records/cases.json
pinned=$here/semantics_controls/plan.json
plan=$work/plan.json
proof=$work/proof
image=SemanticsFlagImage
reached=d5274ced48c5b8d48ee993d53de96ea3eedca73849db95003d6858895c828716

"$semantics_controls" plan "$pinned" >"$plan"
modules=$(jq -r '.flags.modules[]' "$plan")
earlier=$(jq -r '.flags.earlier[]' "$plan")
listings "$semantics" "$work/listings"
mkdir "$work/small" "$work/earlier" "$work/base" "$work/new"
"$semantics_listing" narrow flags "$plan" "$work/listings/armv9.ll" "$work/listings/sail.c.ll" \
    "$work/listings/sail_failure.c.ll" "$work/small"
"$semantics_states" clauses bodies "$plan" "$sail"
"$semantics_states" clauses flags "$plan" "$sail"

# The earlier modules that this proof imports match their own reports.
image extracted bodies "$work/small" "$work/old.json"
sized "$bodies/report.json" 1048576
sized "$bodies/SemanticsImage.lean" 1048576
sized "$runtime/report.json" 8388608
proof_value "$work/old.json" /source >"$work/earlier/SemanticsImage.lean"
cmp -s "$bodies/SemanticsImage.lean" "$work/earlier/SemanticsImage.lean" || proof_die 'earlier image'
for name in $earlier; do
    [ "$name" = SemanticsImage ] || cp "$here/$name.lean" "$work/earlier/"
done
# shellcheck disable=SC2086
"$semantics_controls" digests "$work/earlier" $earlier >"$work/earlier.json"
jq -n --slurpfile b "$bodies/report.json" --slurpfile r "$runtime/report.json" --slurpfile plan "$plan" \
    '$plan[0].flags.earlier | map({key: ., value: (if . == "RuntimeMixedModel"
        then $r[0].files[. + ".lean"] else $b[0].modules[.] end)}) | from_entries' >"$work/tmp/want"
proof_archive compact "$work/tmp/want" >"$work/want.json"
cmp -s "$work/want.json" "$work/earlier.json" || proof_die 'changed earlier module'

image extracted flags "$work/small" "$work/image.json"
proof_value "$work/image.json" /source >"$work/new/$image.lean"
"$semantics_states" fields pinned "$model" >"$work/fields"
"$semantics_states" layout flags "$plan" "$work/image.json" "$work/fields" "$work/old.json" "$model"

# The modules below the two roots.
sh "$here/semantics_link.sh" --modules --semantics "$semantics" --integrated "$integrated" --packet "$packet" \
    --arm "$arm" --out "$work/every"
cp "$here/SemanticsPending.lean" "$work/every/"
queue=$(jq -r '.flags.roots[]' "$plan")
while [ -n "$queue" ]; do
    next=''
    for name in $queue; do
        [ ! -e "$work/base/$name.lean" ] || continue
        [ -e "$work/every/$name.lean" ] || continue
        cp "$work/every/$name.lean" "$work/base/"
        next="$next $(sed -n 's/^import \([A-Za-z0-9_]\{1,\}\).*/\1/p' "$work/base/$name.lean" | tr '\n' ' ')"
    done
    # shellcheck disable=SC2086
    queue=$(printf '%s\n' $next | sort -u)
done
below=$(cd "$work/base" && printf '%s\n' *.lean | sed 's/\.lean$//')
# shellcheck disable=SC2086
"$semantics_controls" digests "$work/base" $below >"$work/below.json"
"$semantics_listing" facts "$plan" "$work/image.json" "$work/base/InnerJoinRows.lean" "$work/listings/armv9.ll" \
    "$work/listings/sail.c.ll" "$work/listings/sail_failure.c.ll" >"$work/facts.json"
echo 'Matched the LLVM text, C layout, Sail clauses and earlier modules.'

for name in $modules; do [ "$name" = "$image" ] || cp "$here/$name.lean" "$work/new/"; done
report() {
    # shellcheck disable=SC2086
    "$semantics_controls" digests "$work/new" $modules >"$work/modules.json"
    "$semantics_controls" audit "$pinned" "$work/logs.json" "$work/new" >"$work/claims.json"
    proof_json "$work/image.json" /summary >"$work/summary.json"
    proof_json "$work/facts.json" /reach >"$work/reach.json"
    proof_json "$work/facts.json" /census >"$work/census.json"
    printf '"%s"\n' "$reached" >"$work/parent.json"
    printf '"%s"\n' "$(sha256 "$bodies/report.json")" >"$work/bodies.json"
    "$semantics_states" recorded flags "$work/native.json"
    jq '[.flags.malformed, .flags.proofs, .flags.changes | length]' "$plan" >"$work/counts.json"
    joined below "$work/below.json" summary "$work/summary.json" reach "$work/reach.json" \
        census "$work/census.json" earlier "$work/earlier.json" bodies "$work/bodies.json" \
        parent "$work/parent.json" modules "$work/modules.json" logs "$work/logs.json" \
        claims "$work/claims.json" native "$work/native.json" controls "$work/counts.json" \
        drivers "$1" >"$work/report.json"
}
current flags

if [ -n "$archive" ]; then
    old=$archive/report.json
    sized "$old" 1048576
    proof_json "$old" /logs >"$work/logs.json"
    proof_json "$old" /native >"$work/native.json"
    member "$old" /drivers >"$work/flags.recorded"
    "$semantics_records" flags "$cases" "$work/flags.current" "$work/flags.recorded" >"$work/drivers.json"
    report "$work/drivers.json"
    cmp -s "$work/report.json" "$old" || proof_die 'changed report'
    sized "$archive/$image.lean" 1048576
    cmp -s "$archive/$image.lean" "$work/new/$image.lean" || proof_die 'changed image'
    printf '%s\n' "$image.lean" bodies report.json >"$work/tmp/names"
    printf '%s\n' SemanticsImage.lean report.json >"$work/tmp/copies"
    if ! holds "$archive" "$work/tmp/names" || ! holds "$archive/bodies" "$work/tmp/copies"; then
        proof_die 'archive inventory'
    fi
    echo "Matched $(cat "$work/claims.json") proof records $(sha256 "$old")"
    finished=yes
    exit 0
fi

lean=$(absolute "$prefix")/bin
if [ -n "$closure" ]; then
    compiled "$closure" "$proof"
else
    proof_archive read "$semantics/reached/report.json" 4194304 "$reached" >"$work/tmp/parent" || exit 1
    proof_lean "$lean"
    proof_replay "$work/base" "$proof" "$jobs"
    mv "$proof"/logs/*.log "$proof/"
    # shellcheck disable=SC2086
    transcripts $below >"$work/got.json"
    jq --slurpfile base "$work/below.json" '.logs | with_entries(select(.key as $k | $base[0] | has($k)))' \
        "$work/tmp/parent" >"$work/tmp/want"
    proof_archive compact "$work/tmp/want" >"$work/want.json"
    cmp -s "$work/got.json" "$work/want.json" || proof_die 'changed proof transcript'
    # shellcheck disable=SC2086
    set -- $below
    echo "Rechecked $# parent modules."
fi
for name in $earlier; do lean_good "$name" "$work/earlier/$name.lean"; done
for name in $modules; do
    lean_good "$name" "$work/new/$name.lean"
    echo "Checked $name"
done
# shellcheck disable=SC2086
transcripts $modules >"$work/logs.json"
"$semantics_controls" audit "$pinned" "$work/logs.json" "$work/new" >"$work/claims.json"

# Compare compiled code with the interpreter on named blocks and on bytes.
trial=$work/trial
mkdir "$trial"
cp "$work/small/armv9.ll" "$trial/flags.ll"
cp "$work/small/sail.c.ll" "$work/small/sail_failure.c.ll" "$trial/"
"$semantics_states" program flags "$plan" "$work/image.json" "$work/fields" "$here/semantics_states/flags.c.in" \
    >"$trial/native.c"
(cd "$trial" && "$cc" -O0 -w -I "$gmp/include" native.c flags.ll sail.c.ll sail_failure.c.ll -L "$gmp/lib" -lgmp \
    -o native) || proof_die 'native decoders'
"$semantics_states" inputs flags >"$trial/inputs"
# Freed memory is overwritten, so a later read of it would show.
code=0
# A stopped child would move the shared offset of a regular file back.
# shellcheck disable=SC2002
cat "$trial/inputs" | MallocScribble=1 "$trial/native" >"$trial/native.out" 2>"$trial/native.err" || code=$?
[ "$code" = 0 ] || proof_die "native decoders $code"
"$semantics_states" stops flags "$trial/native.out" "$trial/native.err" "$work/small/armv9.ll"
interpret flags 600
"$semantics_states" results flags "$trial/inputs" "$trial/native.out" "$trial/lean.out" >"$work/native.json"
jq -r '"Matched compiled and interpreted code on \(.cases) states, \(.bytes) of them in bytes, with \(.exceptions) exceptions and \(.stops) stops."' \
    "$work/native.json"

malformed flags "$work/small"
# The theorem must be the first that the change breaks.
fails() {
    lean_build Changed "$1"
    "$semantics_controls" failure flags Changed "$2" "$status" "$1" "$proof/run.log"
}
# Without a change, every shortened module is accepted.
jq -r '[.flags.proofs[], .flags.changes[] | .[-2:]] | reduce .[] as $x ([]; if index([$x]) then . else . + [$x] end)
    | .[] | join(" ")' "$plan" >"$work/goals"
while read -r goal theorem; do
    "$semantics_controls" until "$work/new/$goal.lean" "$theorem" >"$work/$goal.$theorem.lean"
    lean_build Changed "$work/$goal.$theorem.lean"
    [ "$status" = 0 ] ||
        proof_die "$(printf 'shortened module for %s\n%s' "$theorem" "$(head -c 600 "$proof/run.log")")"
done <"$work/goals"
echo "Accepted $(($(wc -l <"$work/goals"))) shortened modules."
total=$(rows flags proofs)
i=0
while [ "$i" -lt "$total" ]; do
    row=$(jq -r --argjson i "$i" '.flags.proofs[$i] | "\(.[0]) \(.[3]) \(.[4])"' "$plan")
    name=${row%% *} theorem=${row##* }
    goal=${row#* }
    goal=${goal% *}
    "$semantics_controls" statement "$pinned" flags "$i" "$work/new/$name.lean" >"$work/changed.lean"
    if [ "$name" = "$goal" ]; then
        "$semantics_controls" until "$work/changed.lean" "$theorem" >"$work/short.lean"
        fails "$work/short.lean" "$theorem"
    else
        cp "$proof/$name.olean" "$work/before"
        lean_build "$name" "$work/changed.lean"
        [ "$status" = 0 ] || proof_die "$(printf 'changed definition\n%s' "$(head -c 600 "$proof/run.log")")"
        fails "$work/$goal.$theorem.lean" "$theorem"
        cp "$work/before" "$proof/$name.olean"
    fi
    echo "Rejected altered statement in $theorem"
    i=$((i+1))
done
# The modules between the image and the proofs use its tables only.
"$semantics_controls" apart "$work/new" SemanticsFlagHeap SemanticsFlagInstance
total=$(rows flags changes)
i=0
while [ "$i" -lt "$total" ]; do
    row=$(jq -r --argjson i "$i" '.flags.changes[$i] | "\(.[0]) \(.[3]) \(.[4])"' "$plan")
    function=${row%% *} theorem=${row##* }
    goal=${row#* }
    goal=${goal% *}
    alter flags changes "$i" "$work/small"
    image extracted flags "$work/changed" "$work/packet"
    proof_value "$work/packet" /source >"$work/changed.lean"
    "$semantics_controls" table "$work/new/$image.lean" "$work/changed.lean"
    lean_build "$image" "$work/changed.lean"
    [ "$status" = 0 ] || proof_die "$(printf 'changed image\n%s' "$(head -c 600 "$proof/run.log")")"
    fails "$work/$goal.$theorem.lean" "$theorem"
    echo "Rejected altered $function in $theorem"
    i=$((i+1))
done

report "$work/flags.current"
if [ -n "$out" ]; then
    mkdir -p "$(dirname "$out")"
    mkdir "$out" "$out/bodies"
    cp "$work/report.json" "$work/new/$image.lean" "$out/"
    cp "$bodies/report.json" "$bodies/SemanticsImage.lean" "$out/bodies/"
fi
# shellcheck disable=SC2086
set -- $modules
echo "Checked $# new modules. Report $(sha256 "$work/report.json")"
finished=yes
