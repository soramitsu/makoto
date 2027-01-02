#!/usr/bin/env bash
# Source-only and synthetic transcript tests. No release artifacts required.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
s1=$here/../../lean/audit/S1
plan=$here/templates/machine.json
job=$(mktemp -d)
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# == 0 ]]; then
    tool=$(sh "$s1/service_build.sh" s1_joint "$job/build")
else
    tool=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$job"
reject() {
    local rc=0
    "$tool" "$@" >partial 2>error || rc=$?
    [[ $rc == 1 && ! -s partial && -s error ]]
}

# A checked stream must give exactly the old digest field. No prefix,
# extra byte, changed payload or wrong pin can supply a source identity.
pin=ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
printf abc >input
sum=$("$tool" guard-stdin 3 "$pin" <input)
[[ $sum == "$pin" ]]
"$tool" record digest source input -- >original-source
"$tool" record string source "$sum" -- >stream-source
cmp original-source stream-source
reject guard-stdin 3 "$pin" </dev/null
printf ab | reject guard-stdin 3 "$pin"
printf abd | reject guard-stdin 3 "$pin"
printf 'abc\n' | reject guard-stdin 3 "$pin"
reject guard-stdin 3 "${pin%?}e" <input
# Supply complete payloads and their own hashes at both size limits.
reject guard-stdin 0 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 </dev/null
limit=1d05a1711752d58cd7b1a0fc3b865510186533adc6b73b84fba762884acfa52d
printf '%04096d' 0 >boundary
[[ $("$tool" guard-stdin 4096 "$limit" <boundary) == "$limit" ]]
printf 0 >>boundary
reject guard-stdin 4097 9722fa4a83e528278c7f5009da2486e7255af8756a888733a4ceaee449e0f102 <boundary

mkdir -p parent/Example
printf 'def n := 3\n' >parent/Example/A.lean
printf 'import Example.A\r\n' >parent/Test.lean
"$tool" sources parent >map
printf '%s' '["Test","Example.A"]' >names
"$tool" selected parent names >checked
cmp map checked
jq -e '.Test=="import Example.A\r\n" and .["Example.A"]=="def n := 3\n"' map >/dev/null
printf '%s' '["Test","Test"]' >duplicate
reject selected parent duplicate
touch parent/Example.A.lean
reject sources parent
rm parent/Example.A.lean
ln -s Test.lean parent/Other.lean
reject sources parent
rm parent/Other.lean
printf 'Example.A\nTest\n' >all
printf 'Example.A\n' >subset
"$tool" exact map all >checked
cmp checked map
reject exact map subset
"$tool" subset map subset >part
"$tool" merge part map >checked
cmp map checked
reject extend map part
printf '%s' '{"Example.A":"def n := 4\n"}' >bad
reject merge map bad
printf '%s' '{"Test":"import Example.A\r\n"}' >other
"$tool" extend part other >checked
cmp map checked

# Simulate a resumed object tree. The parent link must point at the
# corresponding object even when an unrelated file has identical bytes.
source "$here/replay.sh"
S1_JOINT=$tool
mkdir -p resumed/Example original/Example scanner
cp parent/Example/A.lean resumed/Example/
printf 'olean fixture' >original/Example/A.olean
ln -s "$job/original/Example/A.olean" resumed/Example/A.olean
record digest Example.A resumed/Example/A.lean >sources
record digest Example.A original/Example/A.olean >objects
printf '{}' >empty
header=6f6c65616e
inspect_objects "$job/resumed" sources objects empty "$job/original" >observed
cmp observed objects
cp original/Example/A.olean other.olean
ln -sf "$job/other.olean" resumed/Example/A.olean
if (proof_inventory "$job/resumed" "$job/original") >list 2>error; then exit 1; fi
ln -sf "$job/original/Example/A.olean" resumed/Example/A.olean
ln -s "$job/original" resumed/redirected
if (proof_inventory "$job/resumed" "$job/original") >list 2>error; then exit 1; fi
rm resumed/redirected
proof_inventory "$job/resumed" "$job/original" >list
reject inspect resumed sources objects empty "$header" list -
reject inspect resumed sources objects empty ff list original
printf 'Fextra\n' >>list
reject inspect resumed sources objects empty "$header" list original
proof_inventory "$job/resumed" "$job/original" >list
printf '\n' >>resumed/Example/A.lean
reject inspect resumed sources objects empty "$header" list original

# Source order and the independent import scan are part of the sealed
# replay. A missing scan must fail before report construction.
"$tool" scan scanner map >list
printf '0.lean\n1.lean\n' >expected
cmp list expected
cmp scanner/0.lean parent/Example/A.lean
cmp scanner/1.lean parent/Test.lean
: >scanner/0.imports
reject collect scanner map
printf 'Example.A\n' >scanner/1.imports
"$tool" collect scanner map >observed
jq -e '. == [["Example.A","scanner/0.lean",[]],["Test","scanner/1.lean",["Example.A"]]]' observed >/dev/null

# Check the separately recorded theorem audit and interpreter transcript.
printf '{}' >inputs
printf 'Lean (version 4.30.0, fixture)\n' >version
printf 'Audited 37 theorem declarations.\n' >assumptions
jq -r '.vm[]' "$plan" >vm
jq '.modules | map({key:.,value:[]}) | from_entries' "$plan" >proof-replay
"$tool" machine-report . "$plan" >synthetic
jq -e '(.outputs.replay|length)==21 and (.outputs.vm|length)==10' synthetic >/dev/null
reject machine-check . "$plan" synthetic
printf 'extra\n' >>vm
reject machine-report . "$plan"
jq -r '.vm[]' "$plan" >vm
cp proof-replay before
for change in 'del(.LoanMachineCore)' '.LoanMachineSource=["error: invalid"]' '.LoanMachine=["sorryAx"]'; do
    jq "$change" before >proof-replay
    reject machine-report . "$plan"
done
cp before proof-replay
echo 'another line' >>assumptions
reject machine-report . "$plan"
reject machine-release . "$plan"
bash "$s1/loan_machine.sh" --help >/dev/null
if bash "$s1/loan_machine.sh" --bundle . --combined . --check-report synthetic --jobs 3 >/dev/null 2>&1; then exit 1; fi
for command in loan_counter_final loan_counter_rebase loan_trace loan_nested_sparse loan_recognize loan_loops_receipt; do
    bash "$s1/$command.sh" --help >/dev/null
    if bash "$s1/$command.sh" --jobs 3 >/dev/null 2>&1; then exit 1; fi
done
echo 'Matched checked source inventories and combined replay records. Rejected changed proof inputs.'
