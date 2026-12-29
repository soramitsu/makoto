#!/usr/bin/env bash
# Compare the full checked ledgers, C edits and Lean bodies against the
# original observer's bytes using disposable copies of retained evidence.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [[ $# != 1 ]]; then echo "usage: $0 DIR" >&2; exit 2; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/retry-ledger-test.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1/"{retries.json,clean.json,process.c} "$work/"
if [[ -z ${RETRY_LEDGER:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export RETRY_LEDGER="$work/target/debug/retry_ledger"
fi
run() { bash "$here/check.sh" --history "$work" "$@"; }
run
cp "$work/allocations.json" "$work/original"
cp "$work/clean_allocations.json" "$work/clean"
run --sanitize
cmp "$work/original" "$work/allocations.json"
cmp "$work/clean" "$work/clean_allocations.json"
for module in ObservedHistory ObservedOwnership HistoryReplay CleanReplay; do
    run --module "$module" > "$work/$module"
done
for row in 1 59 2; do
    "$RETRY_LEDGER" change "$row" "$work/process.c" > "$work/change-$row.c"
done
"$RETRY_LEDGER" schedule > "$work/actions"
"$RETRY_LEDGER" lean-source "$here/../HistoryTable.lean.inc" > "$work/HistoryTable.lean"
printf '%s\n' '{"cases":714,"rejected":599,"changed":115}' > "$work/report"
"$RETRY_LEDGER" coverage edits "$work/report"
rc=0
"$RETRY_LEDGER" coverage table "$work/report" > "$work/out" 2> "$work/error" || rc=$?
test "$rc" = 1
test ! -s "$work/out"
grep -Fxq 'changed table projection coverage' "$work/error"
printf '%s\n' '23' > "$work/report"
rc=0
"$RETRY_LEDGER" coverage history "$work/report" > "$work/out" 2> "$work/error" || rc=$?
test "$rc" = 1
test ! -s "$work/out"
grep -Fxq 'changed history control coverage' "$work/error"
(cd "$work" && shasum -a 256 -c - <<'EOF'
74456f03d14fe368d783460ff9503d8030f5c5e83e1443b2904c8e034e3c8262  actions
83abb3d52e3ca14ad1158da61f9e1065764b8bc9ac7301d889484c6eba7c2a77  HistoryTable.lean
b255f03bfcad00b379beca3c15c71ee3acd50a0de13f34242a884a32fc5968e5  allocations.json
fa591b0a46c0ab6321d0ae60ab8880a428f65e850100146fbb459b4cdcea2ecd  clean_allocations.json
dd925c8c06ac26461a2b7a53b795cab31a74ef14be2592f7fb08c36f2e6640be  change-1.c
550ffb73ca870a89450f33f8e96996fb7e7824b154cbb26ea4947c768f65e9b7  change-2.c
1672dfd7b3cecf2f23de053aaf6ad870e96ef2ae7bce0517296f4c827572ced1  change-59.c
0a06ea72c81fe4865f4e21c281bed1ad67ef8a4afb53772e49274b9aaa229d11  CleanReplay
4253e74c0d74fcabfec7680a67b54908c606930d8a2bb6040f8f6f90c0bc256b  HistoryReplay
e5b4536edfbe7a3f1f31f93d855cac5c3a63401bce40220d46b8e034877737e6  ObservedHistory
da892779f5c401753bae73dcd34588800c5873ab689aa5f83825e85e7df4b1da  ObservedOwnership
EOF
)
printf '\n' >> "$work/process.c"
rc=0
"$RETRY_LEDGER" source "$work/process.c" >"$work/out" 2>"$work/error" || rc=$?
test "$rc" = 1
test ! -s "$work/out"
grep -Fxq "review changed process C before allocator replay" "$work/error"
