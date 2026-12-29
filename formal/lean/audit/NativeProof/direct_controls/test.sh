#!/usr/bin/env bash
# Check control preparation and the diagnostic boundary without Lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/direct-controls.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${DIRECT_CONTROLS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export DIRECT_CONTROLS="$work/target/debug/direct_controls"
fi

reject() {
    local rc=0 reason=$1
    shift
    "$DIRECT_CONTROLS" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}
digest() {
    printf '%s  %s\n' "$1" "$2" | shasum -a 256 -c -
}

"$DIRECT_CONTROLS" direct "$here/../capture_proofs/direct.txt" | cmp - "$here/../capture_proofs/direct.txt"
"$DIRECT_CONTROLS" live "$here/live.txt" | cmp - "$here/live.txt"
sed '1d' "$here/live.txt" > "$work/short"
reject 'review direct C module inventory' live "$work/short"
printf 'import Init.X\nimport LocalCTest\nimport Std\nimport Lean\nimport Makoto.V2\n' > "$work/imports"
printf 'LocalCTest\nMakoto.V2\n' > "$work/wanted"
"$DIRECT_CONTROLS" imports "$work/imports" | cmp - "$work/wanted"
"$DIRECT_CONTROLS" cases > "$work/cases"
digest 5248bd641b4ea642d6796112630ab7af92077255db604c36f7951c729fa4c224 "$work/cases"
printf 1 > "$work/failure"
cat > "$work/invalid" <<'LOG'
Invalid.lean:3:24: error: missing final newline
Invalid.lean:4:19: error: unexpected C source character
Invalid.lean:5:27: error: unexpected C source character
Invalid.lean:6:25: error: incomplete C input
Invalid.lean:7:23: error: unexpected C source character
LOG
"$DIRECT_CONTROLS" framing "$work/failure" "$work/invalid"
sed '2d' "$work/invalid" > "$work/bad"
reject 'expected rejection for crlf' framing "$work/failure" "$work/bad"

printf 'size_t size, id;\n' > "$work/original"
printf 'size_t id, size;\n' > "$work/swapped"
"$DIRECT_CONTROLS" layout "$work/original" | cmp - "$work/swapped"
reject 'review Block layout control' layout "$work/swapped"
printf 'error: static assertion failed: registry fields\n' > "$work/assertion"
"$DIRECT_CONTROLS" assert "$work/failure" "$work/assertion"
printf 'error: static assertion failed\nregistry fields\n' > "$work/bad"
reject 'expected registry offset rejection' assert "$work/failure" "$work/bad"

printf 'import Lean\ntheorem site :\n  0 = 1 := by rfl\n\ntheorem other : 2 = 3 := by rfl\n\n' > "$work/Probe.lean"
printf '[1,"Probe","site"]' > "$work/info"
printf 'Probe.lean:3:14: error: type MISMATCH\n' > "$work/diagnostic"
"$DIRECT_CONTROLS" mismatch "$work/info" "$work/diagnostic" "$work/Probe.lean"
for log in 'Probe.lean:5:1: error: rfl' 'Probe.lean:3:1: warning: type mismatch' \
    'Probe.lean:3:1: error: unknown name' 'Other.lean:3:1: error: type mismatch'; do
    printf '%s\n' "$log" > "$work/bad"
    reject 'expected source mismatch in Probe.site' mismatch "$work/info" "$work/bad" "$work/Probe.lean"
done
printf '[0,"Probe","site"]' > "$work/info"
reject 'expected source mismatch in Probe.site' mismatch "$work/info" "$work/diagnostic" "$work/Probe.lean"
echo 'Checked import selection, framing, registry fields and Lean diagnostics. Rejected nine invalid inputs.'

# Exercise the full root inventory with a small synthetic source closure.
# The project prefix and the history must both contribute dependencies.
(
    cd "$work"
    roots=$here/../capture_proofs/direct.txt
    mkdir -p templates earlier project/Makoto/Proof project/audit/NativeProof ordered cycle missing
    while read -r module; do
        printf 'import Earlier\r\n' > "templates/$module.lean.inc"
    done < "$roots"
    printf 'import Lean\n' > project/Makoto/V2.lean
    printf 'import Std\n' > project/Makoto/Proof/Seq.lean
    printf 'import Init\n' > project/audit/NativeProof/AxiomCheck.lean
    printf 'import Makoto.V2\n' > earlier/Earlier.lean
    args=(stage-imports "$roots" "$work/templates" "$work/earlier" "$work/project")
    (cd ordered; "$DIRECT_CONTROLS" "${args[@]}" > plan)
    test "$(wc -l < ordered/plan)" -eq 255
    grep -Fqx $'0\tMakoto.V2' ordered/plan
    grep -Fqx $'1\tEarlier' ordered/plan
    grep -Fqx $'2\tLocalCTest' ordered/plan
    printf 'import Earlier\n' > normalized
    "$DIRECT_CONTROLS" module normalized | cmp - ordered/LocalCTest.lean
    printf 'import LocalCTest\n' > earlier/Earlier.lean
    (cd cycle; reject 'invalid direct C audit input' "${args[@]}")
    rm earlier/Earlier.lean
    (cd missing; reject 'invalid direct C audit input' "${args[@]}")
)
echo 'Checked module layers and normalized source bytes. Rejected a cycle and a missing dependency.'

if [[ $# == 1 ]]; then
    bash "$here/../local_c_direct.sh" --history "$1" --stage-c "$work/c"
    "$DIRECT_CONTROLS" changes "$here/edits.jsonl" "$work/c" > "$work/changes"
    digest d8b97a3953eba4d2ca717aaa7809efb79d1113c0cf12108bd849dbadf1d2cdc9 "$work/changes"
    sed '1d' "$here/edits.jsonl" > "$work/short"
    reject 'review direct C control inventory' changes "$work/short" "$work/c"
    printf '\np[i] >> 4\n' >> "$work/c/observed/transfer_observe.c"
    reject 'review control at observed/transfer_observe.c p[i] >> 4' changes "$here/edits.jsonl" "$work/c"
    echo 'Compared all 96 C edits. Rejected an incomplete inventory and a repeated site.'
fi
