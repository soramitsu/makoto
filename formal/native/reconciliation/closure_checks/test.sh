#!/bin/sh
# Exercise both verification paths without retained binaries or Lean tools.
set -eu
package=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$package/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
if [ "$#" = 0 ]; then
    cp -R "$package/src" "$package/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checks=$work/target/debug/closure_checks
else
    checks=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
reject() {
    if "$checks" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected success for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked batch evidence' err
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
cd -P "$work"
mkdir -p validation/count-run validation/grouped-proof validation/count-proof
echo '{}' >validation/count-run/manifest.json
reject image "$root" validation count-run
echo '{"files":1}' >identity
echo example >validation/SHA256SUMS
reject inventory . . "$root"
echo 'Refused substitutions for both the local study and prior release.'

if ! command -v jq >/dev/null; then exit; fi
gzip -dc "$root/timed_closure/fixtures/adaptive.json.gz" >data
jq -c '.[0][0] | [[.[0],.[4]],[.[1],.[5]],[.[2],"00"],[.[3],"00"]]' data >code
"$checks" parts . >addresses
test "$(wc -c <body)" -eq 1124
test "$(cat addresses)" = '4295042016 4295053472 4295098784'
reject parts .
mv body backup
jq -c '.[1][0]+=1' code >tmp
mv tmp code
reject parts .
jq -c '.[1][0]-=1 | .[0][1] = .[0][1][2:]' code >tmp
mv tmp code
reject parts .

for row in grouped-proof:54:166 count-proof:8:50; do
    folder=validation/${row%%:*}
    counts=${row#*:}
    jq -n --arg prefix "${row%%-*}" --argjson n "${counts%:*}" --argjson total "${counts#*:}" '
      {source:{}, modules:([range($n) | {key:(if .==0 then (if $prefix=="count" then "CountLedger" else "GroupedEntry" end) else $prefix+tostring end),
             value:{lean:"test", theorems:(if .==0 then [range($total)] else [] end)}}] | from_entries)}' \
        >"$folder/report.json"
    jq -r '.modules|keys[]' "$folder/report.json" | while IFS= read -r name; do
        printf 'object %s\n' "$name" >"$folder/$name.olean"
    done
done
mkdir build
count=validation/count-proof/report.json
jq --arg hash "$(digest validation/grouped-proof/report.json)" '.prior_sha256=$hash' "$count" >tmp
mv tmp "$count"
"$checks" parents "$PWD/validation" "$PWD" >version
test "$(cat version)" = test
test "$(find build -name '*.olean' | wc -l)" -eq 62
cmp validation/count-proof/CountLedger.olean build/CountLedger.olean
reject parents "$PWD/validation" "$PWD"
"$checks" earlier validation . >version
test "$(cat version)" = test
echo test >compiler
mkdir closure-proof
printf '%s\n' '{"source":"-- modeled closure image\n","controls":{"rejected":8950,"movz_widths":[]}}' >projection
echo '{}' >records
"$checks" inputs "$root" . validation/count-proof >sources
"$checks" stage . closure-proof >order
test "$(wc -l <order)" -eq 11
reject stage . closure-proof
while IFS= read -r name; do
    jq -r --arg name "$name" '.modules[$name][]' "$package/plan.json" |
        sed "s/^/'/;s/$/' does not depend on any axioms/" >"closure-proof/$name.log"
    echo object >"closure-proof/$name.olean"
done <order
"$checks" report "$root" . closure-proof >closure-proof/report.json
test "$(jq '[.modules[].theorems|length]|add' closure-proof/report.json)" -eq 51
reject retained "$root" . closure-proof
grep -q 'different retained caller files' err
echo other >compiler
reject report "$root" . closure-proof
mv version compiler
cp compiler version
echo 'extra line' >>closure-proof/ClosureImage.log
reject report "$root" . closure-proof
sed '$d' closure-proof/ClosureImage.log >tmp
mv tmp closure-proof/ClosureImage.log
echo 'changed' >>closure-proof/ClosureCalls.lean
reject report "$root" . closure-proof
echo 'Checked caller extraction, 62 imports, 11 source files, 51 ordered reports and altered inputs.'

# Count-first study. The length reader must not treat a raw newline or
# NUL as a header or consume a prefix of a truncated final payload.
mkdir -p study/count-proof outputs
printf 'saved\r\n' >study/count-proof/count-llvm.txt
jq -r 'keys[]' "$package/count.json" >names
while IFS= read -r name; do
    printf '%s\r\n' "$name" >"study/count-proof/$name.log"
done <names
"$checks" count-targets "$root" study outputs >modules
test "$(wc -l <modules)" -eq 8
echo saved >expected
cmp expected outputs/count-llvm.txt
test "$(jq '[.[] | length] | add' "$package/count.json")" = 50
reject count-targets "$root" study outputs
reject count-releases "$root" study outputs
printf '["word","word 0","LLVM byte mismatch at 0",34]\nshort' >outputs/listing-edits
reject count-words "$root" study outputs
i=0
while [ "$i" -lt 299 ]; do
    printf '["word","word %s","LLVM byte mismatch at %s",3]\n\000\n\377' "$i" "$i"
    i=$((i+1))
done >outputs/listing-edits
printf '["listing","LLVM operand","mnemonic",4]\ntext' >>outputs/listing-edits
"$checks" count-words "$root" study outputs >word-plan
test "$(wc -l <word-plan)" -eq 300
printf '\000\n\377' >expected
cmp expected outputs/word-298
test "$(cat outputs/word-299)" = text
cut -f3 word-plan >outputs/rejected
i=1
while [ "$i" -le 14 ]; do
    printf '["ofuda","receipt %s","changed",1]\nx' "$i"
    i=$((i+1))
done >outputs/project-edits
"$checks" count-receipts "$root" study outputs >receipt-plan
{
    cut -f3 receipt-plan
    printf '%s\n' 'duplicate timings' 'wrong object' holdout
    sed 's/$/ dependencies/' modules
} >>outputs/rejected
"$checks" count-controls "$root" study outputs >summary
jq -e '.rejected == 325 and .word_changes == 299 and .other[0] == "LLVM operand" and
       .other[-1] == "CountLedger dependencies"' summary >/dev/null
sed '$d' outputs/rejected >short
mv short outputs/rejected
reject count-controls "$root" study outputs
echo 'word 5' >>outputs/rejected
reject count-controls "$root" study outputs
mkdir -p "study/empty directory"
"$checks" count-copy "$root" "$PWD/study" "$PWD/snapshot"
test -d "snapshot/empty directory"
diff -r study snapshot
reject count-copy "$root" "$PWD/study" "$PWD/snapshot"
reject count-copy "$root" "$PWD/study" "$PWD/study/nested"
test ! -e study/nested
ln -s count-llvm.txt study/count-proof/extra
reject count-copy "$root" "$PWD/study" "$PWD/indirect"
test ! -e indirect
echo 'Checked 325 control labels, 50 declarations, raw payload framing and malformed studies.'

# Stage just the checked grouped imports, then reconstruct the count
# extension from modeled observations. Real study pins remain enforced
# in count-prepare before any production call to count-generate.
mkdir -p replay/build replay/output
"$checks" count-imports "$root" "$PWD/validation" "$PWD/replay" >replay/version
test "$(cat replay/version)" = test
test "$(find replay/build -name '*.olean' | wc -l)" -eq 54
reject count-imports "$root" "$PWD/validation" "$PWD/replay"
reject count-prepare "$root" validation replay
jq '.grouped={manifest_sha256:"first",entry:{address:"0x10"},driver:{calls:[1]},adapter:{ok:1}}' \
    validation/grouped-proof/report.json >updated
mv updated validation/grouped-proof/report.json
echo '{"manifest_sha256":"second","grouped":"first"}' >replay/manifests
echo '{"ok":1}' >replay/spans
echo '{"expression":"guard","start":"0x4","target":"0x10"}' >replay/adapter
echo '{"source":"code","report":{"wrapper":"0x4","calls":[1]}}' >replay/driver
echo listing >replay/count-llvm.txt
printf '%s\n' '{"batch":"0x10"}' '-- adapter' >replay/AdapterCall
printf '%s\n' '{"fast":{"paths":13},"slow":{"paths":20},"loop_sites":226}' '-- code' >replay/CountMachine
jq -n '[["-- Core",[range(31)]],{"one":400,"two":50},[range(16)]]' >replay/related
"$checks" count-generate "$root" validation replay >replay/generated
jq -e '.source|length == 9' replay/generated >/dev/null
"$checks" count-order "$root" validation replay >names
"$checks" stage replay replay/output >written
cmp names written
mv replay/sources saved
sed 's/"loop_sites":226/"loop_sites":225/' replay/CountMachine >updated
mv updated replay/CountMachine
reject count-generate "$root" validation replay
grep -q 'changed ARM64 paths' err
jq '.[1].two = 49' replay/related >updated
mv updated replay/related
reject count-generate "$root" validation replay
grep -q 'changed count projection coverage' err
echo 'Checked 54 prior imports, nine more proof files and changed Core and path coverage.'

# Keep modeled observations separate from the release and LLVM pins.
# This exercises report assembly, including numeric destination ordering.
mkdir -p suite/room suite/grouped suite/build
printf room >suite/mode
echo '{"original":{},"carry":{},"payment":{}}' >suite/prior
echo '{}' >suite/room/projection
for i in $(seq 1 25); do echo '-- old' >"suite/build/Prior$i.lean"; done
for trial in room grouped; do
    dir=suite/$trial
    case $trial in
        room) title=Room sites=452 loop=214 words=290 ;;
        grouped) title=Grouped sites=450 loop=208 words=280
            printf grouped >suite/mode
            echo '{}' >"$dir/projection"
            echo '{}' >"$dir/spans" ;;
    esac
    echo data >"$dir/body"
    echo image >"$dir/measure"
    digest "$dir/measure" >"$dir/manifest"
    echo '-- entry' >"$dir/${title}Entry.lean"
    cat >"$dir/entry" <<JSON
{"address":"0x10","instructions":$words,"destinations":{"52":12,"105":64},
"module_sha256":"$(digest "$dir/${title}Entry.lean")","image_sha256":"$(digest "$dir/measure")",
"body_sha256":"$(digest "$dir/body")"}
JSON
    echo entry >"suite/build/$trial-llvm.txt"
    echo mutation >"suite/build/$trial-changed.txt"
    jq -n --argjson n "$sites" '[["-- Core",[range(12)]],{"x":$n},[range(16)]]' >"$dir/related"
    printf '{"sites":%s,"sha256":"%s"}\n-- iteration\n' "$loop" "$(digest "$dir/body")" >"$dir/${title}Iteration"
    cp replay/adapter replay/driver "$dir/"
    "$checks" "select-$trial" "$root" suite/build "$dir" >"$dir/meta"
    "$checks" select-snapshot "$root" suite/build suite >suite/order
    while IFS= read -r name; do
        echo version >"suite/$name.version"
        echo '[]' >"suite/$name.checked"
    done <suite/order
    "$checks" select-report "$root" suite/build suite >suite/report
    jq -e --argjson n "$words" '(.grouped // .capacity).entry.instructions == $n' suite/report >/dev/null
    test "$(jq -c '.capacity.entry.destinations|keys_unsorted' suite/report)" = '["52","105"]'
    echo other >suite/Prior1.version
    reject select-report "$root" suite/build suite
    grep -q 'different Lean versions' err
    echo version >suite/Prior1.version
    mv suite/source "suite/$trial.inventory"
done
cp suite/grouped.inventory suite/source
echo altered >>suite/build/RoomEntry.lean
reject select-report "$root" suite/build suite
grep -q 'changed proof source' err
reject select-call "$root" suite/build suite/grouped
echo 'Checked the 39 and 54 module reports and rejected changed source and compiler identities.'

# Controls are checked on the generators' binary protocol. No field from
# the input names an output file. Use real payload bytes, including NUL.
mkdir grouped-fixture room-fixture
records() {
    i=0
    while [ "$i" -lt "$1" ]; do
        printf '["%s","label %s","expected reason",3]\nA\000B' "$2" "$i"
        i=$((i+1))
    done
}
records 79 adapter >grouped-fixture/span-edits
"$checks" grouped-spans "$root" . grouped-fixture >rows
test "$(wc -l <rows)" -eq 79
printf 'A\000B' >expected
cmp expected grouped-fixture/span-78
records 78 adapter >room-fixture/span-edits
reject grouped-spans "$root" . room-fixture
records 11 module >grouped-fixture/project-edits
"$checks" grouped-receipts "$root" . grouped-fixture >rows
test "$(wc -l <rows)" -eq 11
records 13 spec >room-fixture/project-edits
"$checks" room-receipts "$root" . room-fixture >rows
test "$(wc -l <rows)" -eq 13
jq -nr 'range(113)|"control \(.)"' >grouped-fixture/rejected
echo '{"wrapper_bit_mutations":2464}' >grouped-fixture/adapter
"$checks" grouped-controls "$root" . grouped-fixture >report
jq -e '.count==113 and (.rejected|length)==113 and .wrapper_bit_mutations==2464' report >/dev/null
head -n 19 grouped-fixture/rejected >room-fixture/rejected
jq -n '{comparison:{changed:[range(1052)],added:[range(583)],removed:[range(110)]},
    core:"observed",ofuda_sha256:"receipt"}' >room-fixture/projection
printf 'code' >room-fixture/linked
jq -n --arg pin "$(digest room-fixture/linked)" '{headroom:$pin}' >room-fixture/observed
"$checks" room-controls "$root" . room-fixture >report
jq -e --arg hash "$(digest room-fixture/linked)" \
    '.count==19 and .linked_sha256==$hash and .headroom_sha256==$hash' report >/dev/null
echo '{"headroom":"changed"}' >room-fixture/observed
reject room-controls "$root" . room-fixture
head -n 5 grouped-fixture/rejected >room-fixture/rejected
"$checks" room-chain "$root" . room-fixture >report
jq -e '.count==5' report >/dev/null
head -n 7 grouped-fixture/rejected >room-fixture/rejected
"$checks" room-inputs "$root" . room-fixture >report
jq -e '.count==7 and .archives==4 and .uuid_changes_accepted==2' report >/dev/null
sed 's/^control 3$/control 4/' grouped-fixture/rejected >tmp
mv tmp grouped-fixture/rejected
reject grouped-controls "$root" . grouped-fixture
echo 'Checked grouped and capacity control counts, binary payloads, reference pins and duplicate refusals.'

# Compare independent runs to a disposable study plan. Leave the release
# pins in the checkout unchanged and require them to reject this fixture.
mkdir -p sample/closure_checks retained/first retained/repeat retained/chain
for name in first repeat chain; do
    echo "$name" >"retained/$name/manifest.json"
done
echo '{"reference":"expected"}' >retained/chain.json
cp retained/chain.json grouped-fixture/chain
for name in first repeat; do
    echo '{"samples":120,"slower":["overflow"]}' >"grouped-fixture/$name"
done
echo paired >comparison.md
cp comparison.md grouped-fixture/comparison.md
jq '{primary_manifest:.manifests["grouped-run"],samples:120,unique_streams:13,primary:{checks:17867493},
    faster:false,missed:.grouped.missed}' "$package/plan.json" >comparison.json
cp comparison.json grouped-fixture/comparison
jq --arg c "$(digest comparison.json)" --arg a "$(digest retained/first/manifest.json)" \
   --arg b "$(digest retained/repeat/manifest.json)" --arg d "$(digest retained/chain/manifest.json)" \
   '.grouped += {first:$a, repeat:$b, chain:$d, comparison:$c}' "$package/plan.json" \
   >sample/closure_checks/plan.json
reject grouped-timing "$root" . grouped-fixture
"$checks" grouped-timing sample . grouped-fixture
echo '{"samples":120,"slower":[]}' >grouped-fixture/first
reject grouped-timing sample . grouped-fixture
cp grouped-fixture/repeat grouped-fixture/first
echo changed >>comparison.md
reject grouped-timing sample . grouped-fixture
echo 'Compared both retained trial manifests, the chained run, elapsed gates and the paired table.'
