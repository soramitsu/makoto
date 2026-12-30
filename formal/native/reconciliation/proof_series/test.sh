#!/bin/sh
# Golden hashes captured from the independent proof and control drivers.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof_series.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
checker=${PROOF_SERIES:-}
if [ -z "$checker" ]; then
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=./target/debug/proof_series
fi
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $*" >&2
        exit 1
    fi
    grep -q 'invalid proof extension' err
}

# Rebuild the three image literals with representative words.
for pair in boundary:Boundary refill:Refill push:Push; do
    stage=${pair%%:*}
    name=${pair#*:}
    file="$here/../${name}Image.lean.in"
    jq -n --arg stage "$stage" '
        {boundary:["CALLER","KERNEL","ADAPTER"],refill:["SETUP","BODY","TABLE"],push:["WORDS"]}[$stage]
        | map({key:.,value:[0,15,16,4660,4294967295]}) | from_entries' > words
    "$checker" render "$stage" words "$file" > "${name}Image.lean"
    cat "$file" "$file" > duplicate
    refuse render "$stage" words duplicate
done
matches BoundaryImage.lean 5e997111cac9e41a3e5bde07c5f0c5ab32add2509c1ef44ce13633f10c7a31ba
matches RefillImage.lean 7d505eb17156076c4a90d808272bc4c72ff681ce79911bf1ed60d120d254094d
matches PushImage.lean ffa68b1209aef373edd77188f0527b0a1b1cc0572faa72851a3fb659ab1cbf5a

# TSV and jq both round large JSON integers in some environments. Preserve
# the exact 64-bit constants when comparing against the independent renderer.
cat > capture <<'JSON'
{"words":[0,4294967295,269484032],
 "growth":{"byte":{"words":[0,4294967295,269484032]},"word":{"words":[0,4294967295,269484032]}},
 "main":{"setup":[0,4294967295,269484032],"dispatch":[0,4294967295,269484032],
         "vtable":7012888580,"return":18446744073709551615},
 "vtables":{"entries":[[0,17375808098319191535,18446744073709551615,4294967296]]}}
JSON
cat > seed <<'JSON'
{"words":[0,4294967295,269484032],"table":[0,17375808098319191535,18446744073709551615,4294967296]}
JSON
"$checker" render capture capture "$here/../CaptureCode.lean.in" > CaptureCode.lean
"$checker" render seed seed "$here/../SeedImage.lean.in" > SeedImage.lean
matches CaptureCode.lean 048f05dfe89df885689f3a12e57ac59997b6c1713e6789c5a7223516ccc5f5e2
matches SeedImage.lean 842663a9a771412231e4b1f542980cf51f047332990e6dd7311252d624b918ff
sed 's/18446744073709551615/18446744073709551616/' capture > bad
refuse render capture bad "$here/../CaptureCode.lean.in"
sed 's/4294967295/4294967296/' seed > bad
refuse render seed bad "$here/../SeedImage.lean.in"
sed 's/@TABLE@/@TABLE@ @TABLE@/' "$here/../SeedImage.lean.in" > duplicate
refuse render seed seed duplicate

# The native build driver takes a predecessor archive. Check the
# historical seeded/ spelling and the order that imports must be built.
cat > route <<'ROUTE'
capture ./push/refill/boundary/projection/seeded/capture/stack
seed ./push/refill/boundary/projection/seeded/capture
projection ./push/refill/boundary/projection/seeded
boundary ./push/refill/boundary/projection
refill ./push/refill/boundary
push ./push/refill
bridge ./push
lifetime .
ROUTE
"$checker" route lifetime "$here/modules.json" > actual
cmp route actual
refuse route acquire "$here/modules.json"
jq '.seed.parent="projection"' "$here/modules.json" > cyclic
refuse route projection cyclic

# Project the five image-derived modules alongside the 105 local files.
# Compare the decoded literals with the independently pinned renderings.
printf null > projection
printf '%s\n' '{"refs":[1]}' > bridge
printf '%s\n' '{"calls":[2]}' > lifetime
for stage in boundary refill push; do
    jq -n --arg stage "$stage" '
        {boundary:["caller","kernel","adapter"],refill:["setup","body","table"],push:["words"]}[$stage]
        | map({key:.,value:[0,15,16,4660,4294967295]}) | from_entries
        | if $stage=="boundary" then [.,{"edits":1}] else . + {"edits":1} end' > observed
    mv observed "$stage"
done
while read -r stage _; do
    "$checker" project "$stage" "$here/modules.json" "$here/.." "$stage" "$stage.machine" > "$stage.src"
    jq -e --slurpfile plan "$here/modules.json" --arg name "$stage" '
        keys == ($plan[0][$name].modules|keys)' "$stage.src" >/dev/null
    case $stage in
        capture) name=CaptureCode ;;
        seed) name=SeedImage ;;
        boundary) name=BoundaryImage ;;
        refill) name=RefillImage ;;
        push) name=PushImage ;;
        *) continue ;;
    esac
    jq -jr --arg name "$name" '.[$name]' "$stage.src" > selected
    cmp "$name.lean" selected
done < route
grep -q 18446744073709551615 capture.machine
grep -q 18446744073709551615 seed.machine
test "$(cat boundary.machine)" = '{"edits":1}'
refuse project capture "$here/modules.json" "$here/.." capture capture.machine
for stage in capture seed projection boundary refill push bridge lifetime; do
    printf '{}' > missing
    refuse project "$stage" "$here/modules.json" "$here/.." missing missing.machine
    test ! -e missing.machine
done
sed 's/4294967295/4294967296/' push > bad
refuse project push "$here/modules.json" "$here/.." bad missing.machine

# Regenerate the report from two private directories. Changes to the
# inherited bytes, dependency log or emitted local source must all fail.
mkdir prior sample
printf '{}' > prior/seed-report.json
cp prior/seed-report.json sample/
printf '{"projection":{"parent":"seed","modules":{"Model":["Example","verified"]}}}' > sample-plan
printf '{"Model":"source"}' > sample-sources
printf 'source' > sample/Model.lean
printf 'object' > sample/Model.olean
printf "'NiuePay.Example.verified' does not depend on any axioms\n" > sample/Model.log
"$checker" inspect projection sample-plan prior sample sample-sources projection.machine > sample-record
jq -e '.modules.Model.theorems|length==1' sample-record >/dev/null
for file in seed-report.json Model.log Model.lean; do
    cp "sample/$file" backup
    printf '!' >> "sample/$file"
    refuse inspect projection sample-plan prior sample sample-sources projection.machine
    mv backup "sample/$file"
done

# Derive local counts from the actual module lists. These small stand-ins
# for image and proof observations exercise the same coverage gates.
for stage in capture seed projection boundary refill push bridge lifetime; do
    jq -n --arg stage "$stage" --slurpfile plan "$here/modules.json" --slurpfile totals "$here/archives.json" '
        def items($n): [range($n)];
        def machine: {
          capture:{words:[0],growth:{byte:{words:[0]},word:{words:[0]}},main:{setup:[0],dispatch:[0]},
                   rejected_bits:{columns:32,byte:32,word:32,setup:32,dispatch:32}},
          seed:{words:items(133),table:items(6),rejected_bits:4256,rejected_data_bits:384},
          boundary:{caller_rejected_bits:9280,storage:{rejected_bits:{a:17056}},
                    retry:{rejected_bits:{b:20928},adapter_calls:[318,675]}},
          refill:{setup:items(29),body:items(84),table:items(12),rejected_bits:3616,rejected_data_bits:768},
          push:{words:items(143),fields:items(18),pushes:items(8),rejected_bits:4576},
          bridge:{coverage:{unique:290},direct_calls:items(13),branches:items(19)},
          lifetime:{rejected_bits:{destructor:1312,incoming:192,failure:352,prologue:192,free:192,binder:192},
                    execution:{masks_per_site:256,cases:1024,body_instructions:31232,header_reads:12288,
                               frees:4096,tail_calls:512,direct_returns:512,visits:([range(40)|1]+[31192])}}
        }[$stage];
        $plan[0][$stage] as $p | $totals[0] as $t |
        {prior:($t[$p.parent].combined // {modules:78,reports:290}),expected:$t[$stage].combined,
         modules:($p.modules|map_values({theorems:(.[1]|split(" "))})),machine:machine,
         controls:items({refill:20,push:25,bridge:61,lifetime:123}[$stage] // 0)}' > extension
    "$checker" coverage "$stage" extension > totals
    jq -e --slurpfile request extension '
        .modules == ($request[0].modules|length) and
        .reports == ([$request[0].modules[].theorems|length]|add)' totals >/dev/null
    for edit in '.prior.reports+=1' '.modules|=del(.[keys[0]])' '.expected.modules+=1'; do
        jq "$edit" extension > bad
        refuse coverage "$stage" bad
    done
    if [ "$stage" != projection ]; then
        jq '.machine={}' extension > bad
        refuse coverage "$stage" bad
    fi
done
# Preserve the sum while leaving one instruction unvisited.
jq '.machine.execution.visits[0]=0 | .machine.execution.visits[1]=2' extension > bad
refuse coverage lifetime bad

# Include each changed paragraph, its namespace and both line bounds.
# Supply the literal targeted by the generator's embedded-word edit.
sed 's/@WORDS@/[0xaa0003f6]/' "$here/../SeedImage.lean.in" > SeedImage.lean
for stage in capture seed projection boundary refill push bridge lifetime acquire; do
    jq -r --arg stage "$stage" --slurpfile plan "$here/modules.json" '
        .[] as $edit | $plan[0][$stage].modules[$edit[0]] as $row |
        $edit[0] + "\t" + ({namespace:$row[0],printed:$row[1],edit:$edit}|tojson)' \
        "$here/$stage.json" > requests
    while IFS="$(printf '\t')" read -r name request; do
        printf '%s\n' "$request" > request
        source="$here/../$name.lean"
        if [ -f "$name.lean" ]; then source="$name.lean"; fi
        if [ ! -f "$name.lean" ]; then cp "$source" "$name.lean"; fi
        "$checker" mutate "$stage" request "$source" >> changed
    done < requests
    mkdir "$stage-jobs"
    "$checker" prepare "$stage" "$here/modules.json" "$here/$stage.json" "$here/.." "$tmp" "$stage-jobs" > plan
    while read -r n name; do
        "$checker" mutate "$stage" "$stage-jobs/$n.request" "$stage-jobs/$n.input" >> native-changes
    done < plan
    cmp changed native-changes
    jq -r '.[].[2]' "$here/$stage.json" > labels
    "$checker" results "$stage" "$here/$stage.json" labels > result
    jq -e --slurpfile edits "$here/$stage.json" '(.lean // .lean_changes)==($edits[0]|map(.[2]))' result >/dev/null
    echo extra >> labels
    refuse results "$stage" "$here/$stage.json" labels
    case $stage in capture|seed|projection) rm native-changes ;; esac
    if [ "$stage" = capture ]; then
        matches changed 6301825469fc2b5ea6df482da0f8cd5327e80f8c4615c00f2145dd362acd1447
        mv changed capture-edits
    fi
    if [ "$stage" = seed ]; then
        matches changed 329769c521956f569aa1adf786c69ce376ea840491fa32712a0b45c419934456
        mv changed seed-edits
    fi
    if [ "$stage" = projection ]; then
        matches changed 25df85dc702d6fc4a57d184e5162cadb3398bfdd6279c784591e68bab3a296f8
        mv changed projection-edits
    fi
done
matches changed 7e9cce94cb80cf868c7e4d2c01354fd79b5b7a0f682afceecdc3fdab4ec94acb

# Compare independent and production dependency readers on a wrapped
# log. Both must reject all seven mutations generated by the driver.
for name in entered position outside saved reloaded; do
    printf "'NiuePay.A64.Deferred.Capture.Projection.Lifetime.Stack.%s' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n" "$name"
done > lifetime-log
"$checker" log-controls lifetime "$here/modules.json" lifetime-log > dependencies
jq -e 'length==5 and all(.[];endswith("[propext, Classical.choice, Quot.sound]"))' dependencies >/dev/null
sed 's/Classical.choice/sorryAx/' lifetime-log > bad
refuse log-controls lifetime "$here/modules.json" bad

mkdir inventory
cp dependencies inventory/
"$checker" inventory lifetime inventory > manifest
test "$(jq -r .dependencies manifest)" = "$(shasum -a 256 dependencies | cut -d' ' -f1)"
ln -s dependencies inventory/link
refuse inventory lifetime inventory

# The original log is hashed independently of the normalized lines.
cat > observation <<'JSON'
{"parent":"seed","previous":{"seed-report.json":"parent","Parent.olean":"old"},
 "files":{"seed-report.json":"parent","Parent.olean":"old","Case.log":"raw",
          "Case.lean":"src","Case.olean":"obj"},
 "modules":{"Case":{"source":"src","namespace":"Example","printed":"a b",
   "log":"'NiuePay.Example.a' does not depend on any axioms\n'NiuePay.Example.b' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"}}}
JSON
"$checker" report projection observation > result
jq -e '.seed_report_sha256=="parent" and .modules.Case.sha256.log=="raw" and
   (.modules.Case.theorems[1] | endswith("[propext, Classical.choice, Quot.sound]"))' result >/dev/null
for edit in '.files.other="extra"' '.files["Parent.olean"]="bad"' 'del(.files["Case.log"])' \
    '.modules.Case.source="other"' '.modules.Case.printed="b a"' '.modules.Case.log+="extra\n"' \
    '.modules.Case.log|=sub("propext";"sorryAx")' '.previous["Case.lean"]="src"'; do
    jq "$edit" observation > bad
    refuse report projection bad
done

# The first two stages use the original short digest key. A module
# without any printed declarations must have an empty dependency log.
for stage in capture seed; do
    parent=$(jq -r --arg k "$stage" '.[$k].parent' "$here/modules.json")
    jq --arg parent "$parent" '
        .parent=$parent | .machine={words:[0,4294967295]} |
        (.previous,.files) |= (del(.["seed-report.json"]) + {($parent+"-report.json"):"prior"}) |
        .modules.Case.printed="" | .modules.Case.log=""' observation > earlier
    "$checker" report "$stage" earlier > result
    jq -e --arg parent "$parent" '
        .[$parent+"_sha256"]=="prior" and (has($parent+"_report_sha256")|not) and
        .machine.words==[0,4294967295] and .modules.Case.theorems==[]' result >/dev/null
    for edit in '.files["Parent.olean"]="bad"' '.modules.Case.log="unexpected"' '.modules.Case.source="other"'; do
        jq "$edit" earlier > bad
        refuse report "$stage" bad
    done
done

jq -n --slurpfile edits "$here/projection.json" --slurpfile plan "$here/modules.json" '
    {edit:$edits[0][0],namespace:$plan[0].projection.namespace}' > projection-edit
cat > projection-diagnostic <<'JSON'
{"exit":1,"first":4,"last":7,"messages":[
 {"severity":"error","fileName":"ProjectionLive.lean","pos":{"line":6},"data":"Tactic `rfl` failed"},
 {"severity":"information","data":"'NiuePay.A64.Deferred.Capture.Projection.directRows' depends on axioms: [sorryAx]"}]}
JSON
"$checker" diagnose projection projection-edit projection-diagnostic | grep -qx 'reversed input'
for edit in '.messages[1].data |= sub("directRows";"wrong")' '.messages[1].data |= sub("sorryAx";"propext")' \
    '.messages[0].pos.line=8' '.messages += [.messages[0]]'; do
    jq "$edit" projection-diagnostic > bad
    refuse diagnose projection projection-edit bad
done

# Capture checks the named theorem's own dependency list, even when
# the next theorem in the same file also fails.
jq -n --slurpfile edits "$here/capture.json" --slurpfile plan "$here/modules.json" '
    {edit:$edits[0][0],namespace:$plan[0].capture.modules.CaptureRetail[0]}' > capture-edit
cat > capture-diagnostic <<'JSON'
{"exit":1,"output":"'NiuePay.A64.Deferred.Capture.Retail.prefix' depends on axioms: [propext,\n sorryAx]\n'other' depends on axioms: [sorryAx]"}
JSON
"$checker" diagnose capture capture-edit capture-diagnostic | grep -qx 'seed transition'
for edit in '.output |= sub("prefix";"other")' '.output |= sub("sorryAx";"propext")' '.exit=0'; do
    jq "$edit" capture-diagnostic > bad
    refuse diagnose capture capture-edit bad
done

# A seed theorem can be private, with the cause following a tactic prefix.
jq -n --slurpfile edits "$here/seed.json" --slurpfile plan "$here/modules.json" '
    {edit:$edits[0][0],namespace:$plan[0].seed.modules.SeedImage[0]}' > seed-edit
cat > seed-diagnostic <<'JSON'
{"exit":1,"first":5,"last":5,"messages":[
 {"severity":"error","fileName":"SeedImage.lean","pos":{"line":5},"data":"Tactic decide failed: goal is false"},
 {"severity":"information","data":"'NiuePay.A64.Deferred.Capture.Generator.Image.assembledEq' depends on axioms: [sorryAx]"}]}
JSON
"$checker" diagnose seed seed-edit seed-diagnostic | grep -qx 'embedded word'
for edit in '.messages[1].data |= sub("assembledEq";"wrong")' '.messages[1].data |= sub("sorryAx";"propext")' \
    '.messages[0].pos.line=6' '.messages += [.messages[0]]' '.messages[0].data="parse error"' '.exit=0'; do
    jq "$edit" seed-diagnostic > bad
    refuse diagnose seed seed-edit bad
done

cat > trial <<'JSON'
{"namespace":"Example","printed":"count",
 "edit":["Case","count","wrong count","1 = 1","2 = 1","Tactic","decide"]}
JSON
printf 'namespace NiuePay.Example\ntheorem count : 1 = 1 := by decide\n\nend NiuePay.Example\n' > original
"$checker" mutate bridge trial original > mutation
tail -n +3 mutation > Case.lean
printf '{"exit":1,"stderr":false,"first":2,"last":2,"messages":[{"severity":"error","fileName":"Case.lean","pos":{"line":2},"endPos":{"line":2},"data":"Tactic decide"}]}\n' > replies
"$checker" diagnose bridge trial replies | grep -qx 'wrong count'
for stage in boundary refill; do
    jq '.messages += [{"severity":"information"}]' replies > info
    "$checker" diagnose "$stage" trial info | grep -qx 'wrong count'
    for extra in '{}' null; do
        jq --argjson value "$extra" '.messages += [$value]' replies > bad
        refuse diagnose "$stage" trial bad
    done
done
for edit in '.exit=0' '.stderr=true' '.messages=[]' '.messages+=.messages' \
    '.messages[0].fileName="Other.lean"' '.first=3' '.messages[0].endPos.line=3' \
    '.messages[0].data="Other failure"'; do
    jq "$edit" replies > bad
    refuse diagnose bridge trial bad
done
if [ "$#" = 1 ]; then
    if "$1/lean" -j1 --json -DautoImplicit=false -DwarningAsError=true Case.lean > log 2> err; then
        exit 1
    else
        test "$?" = 1
        test ! -s err
    fi
    jq --slurpfile messages log '.messages=$messages' replies > actual
    "$checker" observation bridge log err 2 2 1 > diagnosed
    "$checker" diagnose bridge trial diagnosed | grep -qx 'wrong count'
    refuse observation bridge log err 2 2 0
    "$checker" diagnose bridge trial actual | grep -qx 'wrong count'
    "$checker" mutate projection trial original > mutation
    tail -n +3 mutation > Case.lean
    if "$1/lean" -j1 --json -DautoImplicit=false -DwarningAsError=true Case.lean > log 2> err; then
        exit 1
    else
        test "$?" = 1
        test ! -s err
    fi
    jq --slurpfile messages log '.messages=$messages' replies > actual
    "$checker" diagnose projection trial actual | grep -qx 'wrong count'
    "$checker" diagnose seed trial actual | grep -qx 'wrong count'
fi

# A small extension exercises the same source, log and inventory readers
# as an acquisition rebuild. Simulate the previous compiled artifact only.
mkdir inherited local built
: > empty
echo '{}' > machine
echo '{}' > inherited/lifetime-report.json
printf 'previous object\n' > inherited/Prior.olean
cp inherited/* built/
printf '{"acquire":{"parent":"lifetime","modules":{"One":["Example","count"]}}}\n' > plan
cp original local/One.lean
cp original built/One.lean
printf 'object\n' > built/One.olean
printf "'NiuePay.Example.count' depends on axioms: [propext]\n" > built/One.log
"$checker" sources acquire plan local empty > model-sources
"$checker" inventory acquire inherited > previous
"$checker" inventory acquire built > files
"$checker" log acquire plan built One > theorem
"$checker" collect acquire plan model-sources previous files built machine > result
jq -e --slurpfile expected theorem '.modules.One.theorems == $expected[0]' result >/dev/null
printf "unexpected\n" >> built/One.log
refuse log acquire plan built One
refuse collect acquire plan model-sources previous files built machine
"$checker" inventory acquire built > changed
refuse collect acquire plan model-sources previous changed built machine
ln -s Prior.olean built/Alias.olean
refuse inventory acquire built
echo 'Matched 165 theorem edits and checked report and diagnostic controls.'

# Exercise the complete plans with small source and object stand-ins.
# The digest includes both the raw multiline log and the normalized
# dependency reports produced by the original five audit drivers.
table=$here/derivations.json
dir=derivations
mkdir "$dir"
derive() {
    key=$1
    jq -c --arg key "$key" '.[$key] | map_values("fixture")' "$table" > source.json
    jq -r --arg key "$key" '.[$key] | to_entries[] | [.key, .value[]] | @tsv' "$table" |
    while read -r module namespace terms; do
        printf fixture >"$dir/$module.lean"
        printf object >"$dir/$module.olean"
        : >"$dir/$module.log"
        for term in $terms; do
            printf "'NiuePay.%s.%s' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n" \
                "$namespace" "$term" >>"$dir/$module.log"
        done
    done
    "$checker" derive "$key" "$table" source.json request.json "$dir" > "$dir/$2.json"
    matches "$dir/$2.json" "$3"
}
echo '{"lean":"Lean (version 4.30.0, fixture)","projection":{"core":"cfg"}}' >request.json
derive delta report e66ae6d8727d87374706c97843867bf773da1ef458648a0454bbe16358f16f77
jq '.lean="wrong"' request.json >edited
refuse derive delta "$table" source.json edited "$dir"

jq -c --slurpfile table "$table" '{lean, prior:., machine:{body_sha256:$table[0].body,plan:{closure:{calls:[1,2]}}}}' \
    "$dir/report.json" >request.json
derive deferred deferred-report c0629866120629b6e301e5199747d21f7e039f1c44be8d087e438c5eb7aa00d7
jq 'del(.prior.modules.DeltaChecked)' request.json >edited
refuse derive deferred "$table" source.json edited "$dir"

jq -c '{lean, prior:., caller:{image:.machine.plan.closure}}' "$dir/deferred-report.json" >request.json
derive caller caller-report 0cd8696f8b24bef77c2384000ae1bf3f9a462c5face90b85c6ce2133c29ad4b6
jq '.caller.image.calls[0]=2' request.json >edited
refuse derive caller "$table" source.json edited "$dir"
grep -q 'bound caller' err

jq -c '{lean, prior:.}' "$dir/report.json" >request.json
derive induction adaptive-induction 815a762136a5792bebaba959c931f9fa75a733854127571879d5478f2c4f10fe
jq -e '.total_modules == 17 and .total_reports == 88' "$dir/adaptive-induction.json" >/dev/null
jq '.lean="other"' request.json >edited
refuse derive induction "$table" source.json edited "$dir"
printf changed >>"$dir/AdaptiveInduction.lean"
refuse derive induction "$table" source.json request.json "$dir"
grep -q 'source differs' err
printf fixture >"$dir/AdaptiveInduction.lean"
printf unexpected >>"$dir/AdaptiveInduction.log"
refuse derive induction "$table" source.json request.json "$dir"
grep -q 'unexpected dependencies' err

jq -c '{lean, prior:., releases:{trial:1}}' "$dir/adaptive-induction.json" >request.json
derive batch adaptive-batch 1fd2b0b28b567131b893d7af411d8449ab2b3d3985ce9f3f582385ab16b1ab82
jq -e '.total_modules == 21 and .total_reports == 110' "$dir/adaptive-batch.json" >/dev/null
echo 'Matched five derivations with 68 modules and 288 dependency reports.'
