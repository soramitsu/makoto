#!/usr/bin/env bash
# Compare the full proof bodies with their independent reference bytes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [[ $# != 1 ]]; then echo "usage: $0 DIR/core.json" >&2; exit 2; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/table-projection-test.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${TABLE_PROJECTION:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export TABLE_PROJECTION="$work/target/debug/table_projection"
fi
run() { bash "$here/check.sh" --core "$@"; }
printf '%s\n' '{"cases": 511, "rejected": 443, "changed": 68}' > "$work/report"
printf '%s\n' '{"cases": 714, "rejected": 599, "changed": 115}' > "$work/edits-report"
run "$1" | cmp - "$work/report"
run "$1" --edits | cmp - "$work/edits-report"
test "$(run "$1" --updates)" = 9
test "$(run "$1" --history)" = 24
for module in AppendCore SelectedCore MutationCore FreshCore CloneCore ByteLoop EditHelpers RestoreCore UndoCore EditCore GetAllocation SearchExecution; do
    run "$1" --module "$module" > "$work/$module"
done
(cd "$work" && shasum -a 256 -c - <<'EOF'
5b2c66806b5fc6c4a72d23183f97834e6bf8151bfeed27ed1a35162a51ecf3ac  AppendCore
368ed5078667a2721a1936161a2fb437a626914e7f718e11d0528023d38bc094  SelectedCore
448d710cd4772744c4df4288c77c96e80ad2ce3dbb4c9fa9288ba3c1fa737889  MutationCore
7877cfaefad667183de69f749f28bb937d6e77d26ac5c8baf79a43d441ea652e  FreshCore
302fd5616672939a1d6c3bf98aac57731c485895108dd8f834b35d0ad9c07e5e  CloneCore
af5c8220895a23fc24baa5b93a867664c0233dc191dbf0fcecb99db8e32d46bd  ByteLoop
5ed7d80dd848fc97d7249eafed5a8ff3854b7cf8ecad42311c2e26818993c86c  EditHelpers
87f544f30aca0598e1e2cc08c21cfcf315f6164836c6e8f73e2295a47908d237  RestoreCore
b96c84e4eb4c83cf785257560f5518c82ec82d5c977d6a196dca9e01c7381264  UndoCore
a51af9307d30be5060fb777ee4381f2bf7669c1cbec8895cf0ede46a1c8e5aae  EditCore
f7082ab60484a1371c19ad13d574d77a6957285b563cd9e5fed4ce368aeddcb1  GetAllocation
078ea9deb6ce627dffa2527f22a65c03896bff5e2a9f800999bb331214ad4ecc  SearchExecution
EOF
)
reject() {
    local expected=$1 rc=0
    shift
    "$TABLE_PROJECTION" "$@" > "$work/out" 2> "$work/error" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -Fxq "$expected" "$work/error"
}
inputs=("$1" "$here/functions.json" "$here/model.json.in")
sed '1d' "$here/edits.json" > "$work/edits"
reject 'invalid table projection' controls "${inputs[@]}" "$work/edits"
sed 's/@helper@/@helper@@helper@/' "$here/../AppendCore.lean.inc" > "$work/doubled"
reject 'missing or repeated append site @helper@' AppendCore "${inputs[@]}" "$here/edits.json" "$work/doubled"
history=("$1" "$here/history_functions.json" "$here/history_model.json.in")
sed 's/@body@/@body@@body@/' "$here/../RestoreCore.lean.inc" > "$work/doubled"
reject 'missing or repeated restore site @body@' RestoreCore "${history[@]}" "$work/doubled"
sed 's/@resume@//' "$here/../UndoCore.lean.inc" > "$work/removed"
reject 'expected exactly one @resume@ in UndoCore' UndoCore "${history[@]}" "$work/removed"
sed 's/@delete@//' "$here/../EditCore.lean.inc" > "$work/removed"
reject 'missing or repeated edit site @delete@' EditCore "${history[@]}" "$work/removed"
reads=("$1" "$here/read_functions.json" "$here/read_model.json.in" "$here/read_edits.json")
sed 's/@badKey@/@badKey@@badKey@/' "$here/../GetAllocation.lean.inc" > "$work/doubled"
reject 'missing or duplicate badKey projection' GetAllocation "${reads[@]}" "$work/doubled"
sed 's/@mutants@//' "$here/../SearchExecution.lean.inc" > "$work/removed"
reject 'changed search proof slots' SearchExecution "${reads[@]}" "$work/removed"
cat "$work/report" "$work/edits-report"
