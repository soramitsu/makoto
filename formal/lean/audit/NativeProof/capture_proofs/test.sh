#!/usr/bin/env bash
# Smoke test the evidence boundary without requiring an installed Lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
history=$(cd "$1" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/proof-emission.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${CAPTURE_PROOFS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build
    export CAPTURE_PROOFS=$work/target/debug/capture_proofs
fi

check_list() {
    [[ $(wc -l < modules) -eq $1 ]] || exit 1
    while read -r module; do
        test -s "$module.evidence"
        if grep -q '@' "$module.evidence"; then exit 1; fi
    done < modules
}

reject_edit() {
    local bad=$1
    mkdir "$work/$bad"
    (
        cd "$work/$bad"
        cp ../transfer/{records,header,overlaps,edits,local}.json .
        cp ../transfer/stream-modules .
        cp -R "$here/templates" proof_templates
        case $bad in
            missing) printf '[]\n' > local.json ;;
            truncated) sed '1d' ../transfer/stream-modules > stream-modules ;;
            template) sed 's/@limits@//g' "$here/templates/CallerCapture.lean.in" > proof_templates/CallerCapture.lean.in ;;
        esac
        if "$CAPTURE_PROOFS" --transfer > modules; then exit 1; fi
        test ! -s modules
    )
}

mkdir "$work/plain" "$work/transfer" "$work/models" "$work/marker"
cd "$work/models"
python3 -B "$here/../arena_capture.py" --history "$history" --stage-models .
bash "$here/../capture_proofs.sh" --sources > modules
cat "$here/models.txt" "$here/direct.txt" | cmp - modules
while read -r module; do test -s "$module.evidence"; done < modules
# All eight history-dependent sources match the exported reference run.
cat {ArenaRecord,ProvenanceReads,LocalScope,LocalAssign,LocalBypass,LocalBranch,LocalBranchControls,LocalPredicate}.evidence > generated
printf '%s\n' 'a46c5788bc22d838430727a6400ee58a77d29272f4aa10fbf6053883fd58834a  generated' |
    shasum -a 256 -c -

cd "$work/marker"
mkdir -p proof_templates/capture_proofs
cp ../models/portable.json .
cp "$here/"{models,direct}.txt proof_templates/capture_proofs/
cp "$here/../"Arena{,Bytes,Lifetime,Snapshot,Plan,Trace,Relocate}.lean.inc proof_templates/
sed 's/@cleanup@/@calls@/' "$here/../ArenaRecord.lean.inc" > proof_templates/ArenaRecord.lean.inc
rc=0
"$CAPTURE_PROOFS" --sources > modules 2>diagnostic || rc=$?
test "$rc" -eq 1
test ! -s modules
grep -Fxq 'review arena markers' diagnostic
printf '%s' "$(cat portable.json)" > ledger
"$CAPTURE_PROOFS" --export ledger > saved
"$CAPTURE_PROOFS" --compare ledger saved
rc=0
"$CAPTURE_PROOFS" --compare ledger ledger > modules 2>diagnostic || rc=$?
test "$rc" -eq 1
test ! -s modules
grep -Fxq 'changed portable arena trace' diagnostic
echo "Generated 399 source modules. Rejected a repeated marker and a truncated export."

cd "$work/plain"
python3 -B "$here/../arena_capture.py" --history "$history" --plain --stage-proofs .
bash "$here/../capture_proofs.sh" --plain > modules
check_list 2
cd "$work/transfer"
python3 -B "$here/../arena_capture.py" --history "$history" --stage-proofs .
bash "$here/../capture_proofs.sh" --transfer > modules
check_list 47
reject_edit missing
reject_edit truncated
reject_edit template
echo "Generated both search proofs and all 47 joint modules. Rejected three incomplete inputs."
