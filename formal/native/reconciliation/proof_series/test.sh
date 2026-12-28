#!/bin/sh
# Golden hashes captured from the independent proof and control drivers.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof_series.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
checker=./target/debug/proof_series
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
for stage in projection boundary refill push bridge lifetime acquire; do
    jq -r --arg stage "$stage" --slurpfile plan "$here/modules.json" '
        .[] as $edit | $plan[0][$stage].modules[$edit[0]] as $row |
        $edit[0] + "\t" + ({namespace:$row[0],printed:$row[1],edit:$edit}|tojson)' \
        "$here/$stage.json" > requests
    while IFS="$(printf '\t')" read -r name request; do
        printf '%s\n' "$request" > request
        source="$here/../$name.lean"
        if [ -f "$name.lean" ]; then source="$name.lean"; fi
        "$checker" mutate "$stage" request "$source" >> changed
    done < requests
    if [ "$stage" = projection ]; then
        matches changed 25df85dc702d6fc4a57d184e5162cadb3398bfdd6279c784591e68bab3a296f8
        mv changed projection-edits
    fi
done
matches changed 7e9cce94cb80cf868c7e4d2c01354fd79b5b7a0f682afceecdc3fdab4ec94acb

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
fi
echo 'Matched 154 theorem edits and checked report and diagnostic controls.'
