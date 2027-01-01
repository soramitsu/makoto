#!/usr/bin/env bash
# Reopen each native mutation, replay its Lean counterexample and ask
# Saniwa to reject the four changed evidence envelopes.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")/.." && pwd -P)
# shellcheck source=../readers.sh
source "$here/readers.sh"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
checks=${MAKOTO_SCALAR_CHECKS:-$(build_reader saniwa/scalar_checks)}
"$checks" options "$@" >"$work/options" || {
    echo 'usage: verify.sh --scalar-controls --image FILE --core FILE --ofuda FILE --evidence FILE' >&2
    exit 2
}
mkdir "$work/job"
for name in image core ofuda evidence; do
    IFS= read -r -d '' file
    cp "$file" "$work/job/$name"
done <"$work/options"
cd "$work/job"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
MAKOTO_NATIVE_ENTRIES=${MAKOTO_NATIVE_ENTRIES:-$(build_reader saniwa/native_entries)}
MAKOTO_PORTABLE_GOALS=${MAKOTO_PORTABLE_GOALS:-$(build_reader portable_goals)}
MAKOTO_EVIDENCE_BUNDLE=${MAKOTO_EVIDENCE_BUNDLE:-$(build_reader saniwa/evidence_bundle)}
MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(build_reader core_observer)}
export MAKOTO_IMAGE_READER MAKOTO_NATIVE_ENTRIES MAKOTO_PORTABLE_GOALS MAKOTO_EVIDENCE_BUNDLE
export MAKOTO_CORE_OBSERVER
"$MAKOTO_IMAGE_READER" ranges image core >./ranges
"$MAKOTO_IMAGE_READER" index image >./index
"$MAKOTO_NATIVE_ENTRIES" adapter >./adapter
"$checks" prepare core image >./jobs
count=0
while read -r label; do
    sh "$here/../core_observe.sh" terms "$label.dylib" core "$label.ids" >"$label.terms"
    (( count += 1 )) || exit 1
done <./jobs
"$checks" module checks >ScalarCounterexamples.lean
sh "$here/../release/guard_observer/compile.sh" ScalarCounterexamples.lean "$PWD"
echo "Rejected $count native scalar code mutations"
"$checks" requests adapter image evidence >./jobs
while read -r label operation; do
    set -- scalar "$label.dylib" core ofuda "$label"
    if [[ $operation = replay ]]; then set -- "$@" "$label.json"; fi
    if sh "$here/native_evidence.sh" "$@" >reply 2>diagnostic; then
        echo "accepted $label" >&2
        exit 1
    fi
    "$checks" refusal "$label.expected" diagnostic
done <./jobs
