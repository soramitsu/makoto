#!/bin/sh
# Exercise literal fixture planning on synthetic stack and call observations.
# These modules are generation controls. Real fixtures require Lean replay.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/fixture_progress
else
    tool=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
digest() { shasum -a 256 "$1" | cut -c1-64; }
generate() {
    "$tool" "$1" bodies image docs guard parse format crc \
        "$here/../literal_fixture_progress.lean.inc" "$here/Module.lean.inc"
}
reject() {
    status=0
    generate "$1" >partial 2>error || status=$?
    test "$status" = 1
    test ! -s partial
    test -s error
}

mkdir docs guard guard/normal guard/reload parse format crc
printf 'fixture' >image
printf '\000\000\000\000\000\000\000\000\000\000\000\000' >bodies
image=$(digest image)
jq -n '
  def desc($i;$n): [range(8) | [$i,.]] + [$n,0,0,0,0,0,0,0];
  def call($i;$name):
    {pc:(100+4*$i),target:(200+4*$i),cache:($i==1),callee:$name,
     pointers:[0,16,32,84,85,null,null,null,88],x1:1,
     cells:(desc(56;1)+desc(60;8)+desc(70;3)+[range(8)|0]+
            [120,0,0,0,120,58,54,35,null,48,70,69,0,0,1,2,3]+[range(39)|0])};
  {starts:[100,104,108],imports:[],exits:[],probes:[],
   entries:[["literal::prefix_crc","_mk_reuse_fn86","literal::parse"]|to_entries[] |
     {fid:(90+.key),start:(100+4*.key),end:(4+4*.key),paths:1,excluded:0,
      name:{module:"literal",name:("fixture"+(.key|tostring))},
      params:[],requires:[],effects:[],ret:"Unit",frames:[call(.key;.value)]}]}
' >trace
printf 'theorem guardOk (top : Nat) :\n    observes record := by\n' >guard/normal/M.lean
jq --arg im "$image" --arg sha "$(digest guard/normal/M.lean)" '
   {image_sha256:$im,entries:[.entries[] | {name:("literal::"+.name.name),model:"M",sha256:$sha,
       theorems:["guardOk"],start:.start,next_pc:(.start+4),fail:(.start+8)}]}
' trace >guard/normal/normal-guards.json
cp guard/normal/normal-guards.json guard/reload/reload.json
for src in docs/FixtureDomains parse/ParseProgress format/FormatProgress crc/Crc16Progress; do
    echo "$src" >"$src.lean"
done
jq --arg im "$image" --arg sha "$(digest docs/FixtureDomains.lean)" '
   {image_sha256:$im,source_sha256:$sha,unvisited_internal_calls:[],
    sites:[.entries[]|{caller:("literal::"+.name.name),address:.start,target:.frames[0].target}]}
' trace >docs/domains.json
jq -n --arg im "$image" --arg sha "$(digest parse/ParseProgress.lean)" \
    '{image_sha256:$im,proof_sha256:$sha,pc:208}' >parse/literal-parse-progress.json
jq -n --arg im "$image" --arg sha "$(digest format/FormatProgress.lean)" \
    '{image_sha256:$im,proof_sha256:$sha,entries:{_mk_reuse_fn86:{pc:204}}}' >format/literal-format-progress.json
jq -n --arg im "$image" --arg sha "$(digest crc/Crc16Progress.lean)" \
    '{image_sha256:$im,obligation_sha256:$sha,entries:{"literal::prefix_crc":{address:200}}}' >crc/progress.json
generate trace >output
jq -e '.[0].entries as $e |
    ($e|length)==3 and $e["literal::fixture0"].calls[0].count==1 and
    $e["literal::fixture1"].calls[0].cache_records==[84,85] and
    $e["literal::fixture2"].calls[0].slices[1].octets==[120,58,54,35,null,48,70,69] and
    (.[1]|map(.[0]))==["LiteralFixture90","LiteralFixture92","LiteralFixture91"] and
    (.[1][1][1]|contains("(b2 : BitVec 8)") and contains("crc16 58 35 b2 48 70 69")) and
    (.[1][2][1]|contains("FormatProgress.helperReturns"))' output >/dev/null
for i in 0 1 2; do
    jq -jr --argjson i "$i" '.[1][$i][1]' output >source
    test "$(digest source)" = "$(jq -r --argjson i "$i" '.[1][$i][0] as $n | .[0].entries[]|select(.theorem==($n+".nativeReturns")).proof_sha256' output)"
done
jq '.entries[0].frames += .entries[0].frames' trace >duplicate
generate duplicate >again
cmp output again
for edit in '.entries[0].frames[1].x1=0' '.entries[0].frames[0].cells[7][1]=6' \
    '.entries[0].frames[0].cells[8]=255' '.entries[0].frames[0].cells[56]=false' \
    '.entries[0].frames[0].x1=2' '.entries[1].frames[0].cache=false' '.entries[1].ret="Bool"' \
    '.entries[1].frames[0].pointers[4]=null' '.entries[2].frames[0].cells[24]=2' \
    '.entries[2].frames[0].target+=4' '.entries[2].excluded=1' '.entries[2].paths=0' \
    '.entries[2].frames[0].pc+=4' '.entries[2].end-=1' 'del(.entries[2])'; do
    jq "$edit" duplicate >changed
    reject changed
done
for src in docs/FixtureDomains parse/ParseProgress format/FormatProgress crc/Crc16Progress guard/normal/M; do
    cp "$src.lean" original
    printf changed >>"$src.lean"
    reject trace
    mv original "$src.lean"
done
printf changed >>image
reject trace
echo 'Matched literal fixture generation, byte binders, reachability and altered stack and dependency controls.'

# Keep a full-width instruction bound through the two writer transfers.
mkdir empty bulk utf8 guard/text guard/text/domains
printf 'fixture' >image
dd if=/dev/zero of=text.body bs=160 count=1 2>/dev/null
for src in empty/EmptyProgress bulk/BulkEntries utf8/Utf8Complete guard/text/domains/TextFixtureDomains; do
    echo "$src" >"$src.lean"
done
jq -n --arg im "$image" --arg sha "$(digest empty/EmptyProgress.lean)" \
    '{image_sha256:$im,proof_sha256:$sha}' >empty/empty-progress.json
jq -n --arg im "$image" --arg sha "$(digest bulk/BulkEntries.lean)" \
    '{image_sha256:$im,proof_sha256:$sha,entries:{"text::write":{pc:200,instruction_bound_including_ret:"BOUND"}}}' |
    sed 's/"BOUND"/682529530727253409894/' >bulk/bulk-progress.json
jq -n --arg im "$image" --arg sha "$(digest utf8/Utf8Complete.lean)" \
    '{image_sha256:$im,source_sha256:$sha,start:100}' >utf8/utf8-complete.json
name=text::owns_validated_bytes_and_preserves_failures
jq -n --arg im "$image" --arg name "$name" --arg sha "$(digest guard/normal/M.lean)" '
   {image_sha256:$im,entries:[{name:$name,model:"M",sha256:$sha,
       theorems:["guardOk"],start:1000,next_pc:1152,fail:1156,check:1128,reload:1128}]}
' >guard/normal/normal-guards.json
cp guard/normal/normal-guards.json guard/reload/reload.json
jq -n --arg im "$image" --arg name "$name" --arg sha "$(digest guard/text/domains/TextFixtureDomains.lean)" '
   {image_sha256:$im,source_sha256:$sha,sites:
    ([range(2) | {caller:$name,pc:(1000+4*.),target:100,callee:"simdutf8::valid_utf8",start:0,end:2,bytes:2}]+
     [range(2) | {caller:$name,pc:(1008+4*.),target:200,callee:"text::write",used:2,layout:1}])}
' >guard/text/domains/domains.json
jq -n '{start:1000,write:200,utf:100,imports:[],probes:[],exits:[],
 graph:[range(40) | (1004+4*.) as $q |
    if .<2 then ["call",[100,$q]] elif .<4 then ["call",[200,$q]]
    elif .==37 then ["choose",[1152,1156]] elif .==38 then ["return",[]]
    elif .==39 then ["stop",[]] else ["next",[$q]] end]}' >text
text_progress() {
    "$tool" --text "$1" text.body image empty bulk utf8 guard \
        "$here/../text_fixture_progress.lean.inc" "$here/Text.lean.inc"
}
reject_text() {
    status=0
    text_progress "$1" >partial 2>error || status=$?
    test "$status" = 1
    test ! -s partial
    test -s error
}
text_progress text >output
jq -jr '.[1]' output >source
test "$(digest source)" = "$(jq -r '.[0].proof_sha256' output)"
grep -qF 'Returns Child confirmed 1000 1365059061454506828141' source
grep -qF '.zeroed fill (node1120 cert)' source
grep -qF '.guardPassed (by decide +kernel) cert (node1152 cert)' source
for edit in '.graph[0][1][0]=200' '.graph[2][1][1]=1000' '.graph[37][1][0]=1156' \
    '.graph[5]=["return",[]] | .graph[0]=["next",[1020]]' '.graph[0][1][1]=1088' \
    '.graph[30]=["stop",[]]' '.graph[5][1]=[1021]' '.graph[8][1]=[1096]' '.write=100' '.utf=104'; do
    jq "$edit" text >changed
    reject_text changed
done
loans=guard/text/domains/domains.json
cp "$loans" original
for edit in '.sites[2].pc=1012' '.sites[2].layout=0' '.sites[0].bytes=3' '.sites[3].used=3' 'del(.sites[1])'; do
    jq "$edit" original >"$loans"
    reject_text text
done
mv original "$loans"
for src in empty/EmptyProgress bulk/BulkEntries utf8/Utf8Complete guard/text/domains/TextFixtureDomains; do
    cp "$src.lean" original
    printf changed >>"$src.lean"
    reject_text text
    mv original "$src.lean"
done
echo 'Matched the 128-bit Text bound and rejected altered dependencies, loans, branch summaries and graph edges.'

# Four cache states and nine branch shapes come from the linked observer.
for bit in 0 1 2 3; do
    mkdir "cache$bit"
    printf 'namespace FormatCases%s\n' "$bit" >"cache$bit/FormatCases$bit.lean"
done
jq -n '
    [[1000,100],[1004,100],[1008,200]] as $calls |
    {start:1000,pub:900,symbol:"_mk_cache",memcpy:800,utf:100,crc:200,
     cases:[range(4) as $i |
        ["FormatCases\($i)",[range(9) | [.,"[]",if .==0 then $calls else [] end,12,.==0]],
        [range(9) | {cache_ready:$i,steps:12,guards:[],callees:(if .==0 then $calls else [] end)}],
        "x","(x : Bool)"]]}' >observed
formatter() {
    "$tool" --format "$1" image bodies bodies utf8 crc . \
        "$here/../literal_format_progress.lean.inc" "$here/Formatter.lean.inc"
}
formatter observed >output
jq -jr '.[1]' output >source
test "$(digest source)" = "$(jq -r '.[0].proof_sha256' output)"
test "$(digest cache3/FormatCases3.lean)" = "$(jq -r '.[0].partition_sha256.FormatCases3' output)"
jq -e '.[0] | (.admitted_paths|length)==36 and .entries["literal::format"].pc==900' output >/dev/null
grep -qF 'theorem reachedLoopRejected' source
for edit in '.crc=201' '.utf=200' '.start=1001' 'del(.cases[2])' 'del(.cases[2][1][1])' \
    '.cases[0][1][0][2][0][0]=1001' '.cases[3][1][0][2][0][1]=800' '.cases[0][1][0][4]=false' \
    '.cases[2][2][0].steps+=1' '.cases[2][2][0].callees=[]' '.cases[3][3]="other"'; do
    jq "$edit" observed >changed
    status=0
    formatter changed >partial 2>error || status=$?
    test "$status" = 1
    test ! -s partial
    test -s error
done

mkdir arguments
for input in ParseArguments.lean problem.cnf refutation.lrat; do
    printf '%s\n' "$input" >"arguments/$input"
done
jq -n '{utf:100,crc:200,start:900,seen:3,variants:2,head:904,calls:[[900,100],[908,200]],controls:3}' >parser
parse_progress() {
    "$tool" --parse parser image bodies parse/ParseProgress.lean utf8 crc arguments
}
parse_progress >report
jq -e '.entry=="literal::parse" and .calls=={"900":100,"908":200} and
       .mutation_controls==4 and .words==3' report >/dev/null
test "$(digest parse/ParseProgress.lean)" = "$(jq -r '.proof_sha256' report)"
for input in arguments/ParseArguments.lean arguments/problem.cnf arguments/refutation.lrat \
             utf8/Utf8Complete.lean crc/Crc16Progress.lean; do
    mv "$input" missing
    status=0
    parse_progress >partial 2>error || status=$?
    test "$status" = 1
    test ! -s partial
    test -s error
    mv missing "$input"
done
echo 'Matched the formatter and parser handoffs and rejected changed calls and missing proof inputs.'

# Reconstruct both closed fixture ranges from a small Core and linked table.
# These bytes exercise the reader only. The full check runs the independent
# interpreter, Lean and leanchecker on the release image.
mkdir linked
cd linked
cat >core <<'JSON'
{"fns":[{"name":{"module":"payload","name":"byte_and_string_payloads"}},
 {"name":{"module":"text","name":"owns_validated_bytes_and_preserves_failures"}},
 {"name":{"module":"simdutf8","name":"valid_utf8"}},
 {"name":{"module":"text","name":"write"}}]}
JSON
echo '[[0,16,0,4],[1,20,4,180],[2,200,184,4],[3,204,188,4]]' >ranges
echo '{"functions":[[16,0,4],[20,4,180],[200,184,4],[204,188,4]],"text":0,"sections":[[0,0,16,192,0]]}' >index
echo '{"imports":[[300,"_exit"],[304,"_memcpy"],[308,"___stack_chk_fail"]],"probes":[16]}' >links
printf '%0192d' 0 >image
"$tool" --views core ranges image index links >views
jq -e '.address=={offset:0,addr:16} and .base==16 and .copy==304 and .call==808464432 and
    .flow.start==16 and .edges.stops==[300,308] and .progress.start==20 and
    .progress.utf==200 and .progress.write==204 and .progress.imports==[300,304,308]' views >/dev/null
"$tool" --layout index links >layout
jq -e '.starts==[16,20,200,204] and .exits==[300,308] and .probes==[16]' layout >/dev/null
"$tool" --short core ranges image >short
"$tool" --body core ranges image >body
test "$(wc -c <short)" -eq 4
test "$(wc -c <body)" -eq 180
echo '{"word":1,"offset":0}' >patch
"$tool" --change patch short >edited
test "$(xxd -p edited)" = 01000000
echo '[{"whole_instruction_bound":1365059061454506828216},"proof"]' >pair
"$tool" --record pair >record
test "$("$tool" --bound record)" = 1365059061454506828216
"$tool" --object record edited >receipt
test "$("$tool" --bound receipt)" = 1365059061454506828216
test "$(jq -r .olean_sha256 receipt)" = "$(digest edited)"
"$tool" --closed record short image >receipt
test "$(jq -r .source_sha256 receipt)" = "$(digest short)"
test "$(jq -r .image_sha256 receipt)" = "$(digest image)"
denied() {
    if "$tool" "$@" >partial 2>error || test -s partial; then
        echo "Accepted or emitted partial results from $1" >&2
        exit 1
    fi
}
echo '{"word":1,"offset":1}' >patch
denied --change patch short
echo '{"word":4294967296,"offset":0}' >patch
denied --change patch short
jq '.[1][3]=176' ranges >changed
denied --views core changed image index links
jq '.[2]=.[1]' ranges >changed
denied --body core changed image
jq '.imports+=[[312,"_memcpy"]]' links >changed
denied --views core ranges image index changed
denied --record record
denied --bound pair
: >empty
denied --object record empty
denied --closed record short empty
echo 'Checked linked fixture ranges, mutation bytes and exact instruction counts.'
