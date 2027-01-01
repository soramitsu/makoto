#!/usr/bin/env bash
# Exercise the inventory reader without invoking a verifier on an incomplete release.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
f=$here/fixture
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-selected-reader.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${SELECTED_SOURCES:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SELECTED_SOURCES=$work/target/debug/selected_sources
fi
reject() {
    if "$SELECTED_SOURCES" "$@" > "$work/out" 2> "$work/error"; then
        echo 'Expected the altered selected proof inputs to be rejected' >&2
        exit 1
    fi
    [[ ! -s $work/out && ! -e $work/refused/report ]] || exit 1
    grep -q 'Verifier report, source inventory or selected receipt mismatch' "$work/error"
}
mkdir "$work/accepted" "$work/refused"
manifest=$f/manifest.json
event=$f/verify.jsonl
"$SELECTED_SOURCES" verify "$manifest" "$event" makoto-linear unreviewed > "$work/status"
grep -qx 'Verified sha256:673cc99b463de50502bb89247e46fd8fdbafbc55e23008ebd3ffbc0071e53270' "$work/status"
reject verify "$manifest" "$event" makoto-linear reviewed
reject verify "$manifest" "$event" lean4 unreviewed
cat "$event" "$event" > "$work/duplicate"
reject verify "$manifest" "$work/duplicate" makoto-linear unreviewed
sed 's/"accepted"/"rejected"/' "$event" > "$work/changed"
reject verify "$manifest" "$work/changed" makoto-linear unreviewed
cp "$manifest" "$work/edit"
printf '\n' >> "$work/edit"
reject verify "$work/edit" "$event" makoto-linear unreviewed
"$SELECTED_SOURCES" plan service "$manifest" "$f/evidence" "$f/syntax.json" "$here" "$work/accepted" controls
(cd "$work/accepted" && shasum -a 256 -c "$f/expected.sha256")
grep -qx 'Rejected 4 changed service receipts.' "$work/accepted/progress"
grep -qx 'settlement: Lean proofs complete, bounds=1, contiguous=0, distinct=1.' "$work/accepted/report"
for edit in 's/"assumptions":\[\]/"assumptions":["extra"]/' 's/"axioms":\[\]/"axioms":["extra"]/' \
    's/"tree":"sha256:7e7a/"tree":"sha256:0e7a/' 's|"saniwa_profile":"makoto-linear/4"|"saniwa_profile":"makoto-linear/3"|' \
    's/"goal":"sha256:14e8/"goal":"sha256:04e8/'; do
    sed "$edit" "$manifest" > "$work/edit"
    reject plan service "$work/edit" "$f/evidence" "$f/syntax.json" "$here" "$work/refused" controls
done
sed 's/main::zero_quantity/main::other/' "$f/syntax.json" > "$work/edit"
reject plan service "$manifest" "$f/evidence" "$work/edit" "$here" "$work/refused" plain
cp -R "$f/evidence" "$work/evidence"
printf '\n' >> "$work/evidence/c13e1021230eefff2ea78a47926eb84e37e17cf520c7b5fb060e56115e0d164e"
reject plan service "$manifest" "$work/evidence" "$f/syntax.json" "$here" "$work/refused" plain
echo 'Reproduced the settlement proof and rejected changes to the verifier event, source inventory and receipt.'
