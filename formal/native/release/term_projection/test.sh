#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/term_projection
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# Keep v10 without retaining v1 or the dead read from dirty.
cat > "$temp/trace" <<'JSON'
{"name":"scalar","vars":["a0","a1","dirty"],
 "lines":[["v0",64,"dirty"],["v1",64,"a1"],["v10",64,"a0"],["v2",0,"v10 == a0"]],
 "roots":[["v2","v10"]]}
JSON
printf '%s\n%s\n%s\n%s' 'def scalar (a0 a1 : BitVec 64) : Bool × BitVec 64 :=' \
    '  let v10 : BitVec 64 := a0' '  let v2 : Bool := v10 == a0' '  (v2,v10)' > "$temp/expected"
"$bin" primitive "$temp/trace" > "$temp/got"
cmp "$temp/got" "$temp/expected"
for change in '.roots[0][1] = "v0"' '.lines[2][2] = "v2"' '.lines[0][0] = "v1"'; do
    jq "$change" "$temp/trace" > "$temp/change"
    reject primitive "$temp/change"
done

# Symbolic traces from the release image. The expected Lean bytes were
# generated independently before the driver change.
test "$("$bin" encoder "$here/encoder.json" | digest)" = d4ab2993644d10bbc84d311d23ef127e8dee90f511adf33861990e658ffdc458
jq --rawfile audit "$here/../../core_axioms.lean.inc" '.audit = $audit' "$here/word.json" > "$temp/word"
test "$("$bin" word "$temp/word" | digest)" = abca93a1d7c11874421c07f991637dfde2c51437c42dd2f417db8dccb1d4e67b
for change in '.visited[2] = 1' '.layout[3][0] = 25' '.size = 41' '.roots[0][1] = "out0"'; do
    jq "$change" "$here/encoder.json" > "$temp/change"
    reject encoder "$temp/change"
done

# Check the designated byte and deny a second, unobserved memory read.
echo '{"vars":["observe"],"lines":[["v",8,"initialBytes observe"]],"roots":[["true","v"]],"audit":""}' > "$temp/byte"
"$bin" word "$temp/byte" | grep -q 'let v : BitVec 8 := old'
sed 's/initialBytes observe/initialBytes other/' "$temp/byte" > "$temp/change"
reject word "$temp/change"
echo '[0,4162939138,0]' > "$temp/code"
test "$("$bin" word-edit "$temp/code")" = '{"index":1,"original":4162939138,"altered":4162939137}'
for words in '[0]' '[4162939138,4162939138]'; do
    echo "$words" > "$temp/change"
    reject word-edit "$temp/change"
done

# A backwards BL, then two forwards BLs. Every target must occur once.
echo '{"base":4096,"targets":[4092,4128,4132],"code":[2550136831,2483027975,2483027975]}' > "$temp/calls"
test "$("$bin" calls "$temp/calls")" = '[[0,0,335544321],[1,1,335544321],[2,2,335544321]]'
for change in '.code[0] = 0' '.code += [2483027974]'; do
    jq "$change" "$temp/calls" > "$temp/change"
    reject calls "$temp/change"
done

# Expected hashes recorded from the independent Python generators.
jq -n --rawfile template "$here/../frame_success.lean.inc" '{template:$template}' > "$temp/template"
test "$("$bin" parts "$temp/template" | digest)" = 12523faf59f13c7214d55dfddfa826cc219eb96fe9145a75591d66a365640094
for seal in true false; do
    jq -n --argjson seal "$seal" --rawfile audit "$here/../../core_axioms.lean.inc" \
        '{seal:$seal,audit:$audit}' > "$temp/admission"
    expected=3696a962cec541aadd04e7fa68d7fa8075d560a0f66e85ea6e4b6ac079af99f2
    if [ "$seal" = false ]; then
        expected=ffad8061192a4e3a62787db34025d2a4f8eb1acdbec81ea809411cad9e07be5b
    fi
    test "$("$bin" admission "$temp/admission" | jq -jr '.[1]' | digest)" = "$expected"
done

jq -n '{image_sha256:"i",core:"c",ofuda:"o"} as $base |
    {ids:($base + {source_sha256:"d"}),writer:($base + {definitions_sha256:"d"}),
     header:$base,primitives:$base,word:$base,obligations:[
       {class:"postcondition",id:"frame::write_word#2"}, {class:"other",id:"frame::write_word#3"},
       {class:"postcondition",id:"frame::write_word#1"}]}' > "$temp/reports"
"$bin" word-inputs "$temp/reports" | jq -e '.source_postconditions == ["frame::write_word#2","frame::write_word#1"]' >/dev/null
"$bin" success-inputs "$temp/reports" | jq -e '(.entries|length) == 2' >/dev/null
for change in '.writer.core = "stale"' '.writer.definitions_sha256 = "old"' '.obligations = []'; do
    jq "$change" "$temp/reports" > "$temp/change"
    reject word-inputs "$temp/change"
done
for change in '.word.ofuda = "stale"' '.writer.core = "bad"' '.primitives.image_sha256 = "old"'; do
    jq "$change" "$temp/reports" > "$temp/change"
    reject success-inputs "$temp/change"
done
echo 'Encoder, byte-store and frame projection checks passed'

# Use the same templates as the live header observer. Bind each positional
# template value independently of the fixture and compare the full packet.
header() {
    case "$2" in
        progress)
            jq --rawfile model "$here/../header_progress.lean.inc" \
                --rawfile template "$here/header_progress.lean.inc" \
                --rawfile entry "$here/header_entry.lean.inc" \
                '.progress + {model:$model, template:$template, entry:($entry|rtrimstr("\n"))}' \
                "$here/header.json" > "$temp/$1" ;;
        stores)
            jq --arg name "$1" '.[$name]' "$here/header.json" > "$temp/$1" ;;
        *)
            jq --arg name "$1" --rawfile model "$here/header.lean.inc" \
                --rawfile any_order "$here/any_order.lean.inc" \
                --rawfile template "$here/header_$2.lean.inc" \
                '.[$name] + {model:$model, any_order:$any_order, template:$template}' \
                "$here/header.json" > "$temp/$1" ;;
    esac
    "$bin" "header-$2" "$temp/$1" > "$temp/$1.out"
    test "$(digest < "$temp/$1.out")" = "$3"
}

header slotsPlain slots 17075c56b7517fcaa5adce858db643258b421c6896c328035879a60549320971
header slotsPadded slots 9b21b7b528da4c2d42fbd7ac41106e2bb5dccc859030c3b93822b27d71978954
header guardsPlain guards 9e2c9d8e5ed7dddbf6025eecaa099e4a5ee8a76c4ed499bd44b92f4154d43f27
header guardsPadded guards 4f3af71f0912dd7a5fce9153e5a2845108bd7f41544bf30a7e939617b473f751
header result result 9f705492b249dfa55573473360ba4147e9d6e8f04e6d673ddc24810da1d3ea38
header progress progress b8caaec20e9f855630a649c09cfa1a7ce2f86f87f7fdbb32ecebfe179bf4dc8e
header storesResult stores c1924f888b4b0e02d5f17715e7447c0550275f1b6e97bf03474ebfdf40809cea
header storesWriter stores a9ccb69ed6d7114d06edb8f21df49c3a7c66db7577881d8b58ebcb266c27d7b1

jq -e '.[1]["frame::write_header"].instruction_bound_including_ret == 145' "$temp/progress.out" >/dev/null
jq -e '(.reached_indirect_stores | length) == 9 and
       (.unreachable_on_source_domain | length) == 36' "$temp/storesWriter.out" >/dev/null
jq -e '.instructions == 149 and (.indirect_store_pcs | length) == 7' "$temp/storesResult.out" >/dev/null

for edit in '.windows = []' '.widths[2] = 0' 'del(.widths[2])'; do
    jq "$edit" "$temp/slotsPlain" > "$temp/change"
    reject header-slots "$temp/change"
done
for edit in '.predicates[0][0] += 1' '.predicates[0][2] = 1'; do
    jq "$edit" "$temp/guardsPadded" > "$temp/change"
    reject header-guards "$temp/change"
done
for edit in '.roots[2] = .roots[0]' '.windows[1][1] = 33' '.lines[0][0] = .vars[0]'; do
    jq "$edit" "$temp/result" > "$temp/change"
    reject header-result "$temp/change"
done
for edit in 'del(.paths[0])' '.paths[0].word_sites += .paths[0].word_sites' '.paths[1].word_sites = [0]' \
            '.paths[1].visits[0] = 0' '.paths |= reverse' '.bound = 0'; do
    jq "$edit" "$temp/progress" > "$temp/change"
    reject header-progress "$temp/change"
done
for edit in 'del(.visits[0])' 'del(.writes[0])' '.static[0] += 1'; do
    jq "$edit" "$temp/storesResult" > "$temp/change"
    reject header-stores "$temp/change"
done
jq 'del(.writes[0])' "$temp/storesWriter" > "$temp/change"
reject header-stores "$temp/change"
echo 'Header footprints, bounded decoder, branch observations and progress checks passed'

# Multiple symbolic paths share a call. Sort the path names lexically
# and preserve a single entry per call in the published inventory.
jq -cn --rawfile template "$here/header_frame.lean.inc" --rawfile model "$here/header.lean.inc" \
    --rawfile order "$here/any_order.lean.inc" '{
    vars:["out","cap"],widths:[64,64],lines:[["v1",0,"true"],["v2",0,"false"],["v10",0,"true"]],
    roots:["v1","v1"],paths:["v10","v2"],words:5,start:40,reached:[40,44,48,56],indirect:[52],expected:[4,2],
    events:[[48,"later","v2","out","cap"],[44,"earlier","v2","out","cap"],[44,"earlier","v10","out","cap"]],
    template:$template,model:$model,any_order:$order
}' > "$temp/frame"
"$bin" header-frame "$temp/frame" > "$temp/frame-result"
test "$(digest < "$temp/frame-result")" = 1455294e8c2d7222ec3977011ca693898028cdcc6b274195f15e7cccfb3bc23e
jq -e '.[1].reachable_words==4 and .[1].symbolic_paths==2 and
       .[1].source_unreachable_stores==[52] and .[1].callee_windows==[[44,"earlier"],[48,"later"]]' \
    "$temp/frame-result" > /dev/null
jq '.events |= reverse' "$temp/frame" > "$temp/change"
"$bin" header-frame "$temp/change" | cmp "$temp/frame-result" -
for edit in '.expected[0]+=1' '.expected[1]-=1' '.indirect=[48]' '.paths[0]="v2"' \
            '.events[0][0]=52' '.events[1][1]="wrong"' '.events[2][2]="v0"' \
            '.reached[2]=44' '.reached[3]=60' '.reached[3]=55'; do
    jq "$edit" "$temp/frame" > "$temp/change"
    reject header-frame "$temp/change"
done
echo 'Frame path counts, linked write windows and unreachable-store controls passed'

# Backwards slice from a formatter predicate containing several names.
jq '.roots = [["[(4,v10),(8,v2)]"]]' "$temp/trace" > "$temp/formatter"
"$bin" bindings "$temp/formatter" > "$temp/got"
printf '%s\n%s\n%s' '  let v10 : BitVec 64 := a0' '  let v2 : Bool := v10 == a0' \
    '  [(4,v10),(8,v2)]' > "$temp/expected"
cmp "$temp/got" "$temp/expected"
jq '.lines[2][2]="v2"' "$temp/formatter" > "$temp/change"
reject bindings "$temp/change"

# Archived symbolic observations use the same templates as the live host.
trace="$here/handoff.json"
jq --rawfile template "$here/../prepared_crc_call.lean.inc" \
    '.writer + {template:$template}' "$trace" > "$temp/writer"
jq --rawfile template "$here/open_registers.lean.inc" \
    '.reader + {template:$template}' "$trace" > "$temp/reader"
for key in observed calls; do
    jq --arg key "$key" --rawfile template "$here/open_$key.lean.inc" \
        --rawfile audit "$here/../../core_axioms.lean.inc" \
        '.[$key] + {template:$template,audit:$audit}' "$trace" > "$temp/$key"
done
jq '.stack' "$trace" > "$temp/stack"
"$bin" crc-writer "$temp/writer" > "$temp/a"
"$bin" crc-reader "$temp/reader" > "$temp/b"
"$bin" open-result "$temp/observed" > "$temp/c"
"$bin" open-calls "$temp/calls" > "$temp/d"
"$bin" open-stack "$temp/stack" > "$temp/e"
jq '{ids:{"frame::inspect_header_bounded":71},entries:{
    "frame::inspect_header_bounded":{code:(.seen|map(0))},
    "frame::read_word":{base:.read_word,code:.code}}}' "$temp/stack" > "$temp/bounded"
jq '{seen:(.seen|map(.[1])),calls:[.read_word]}' "$temp/stack" > "$temp/execution"
"$bin" linked-stack "$temp/bounded" "$temp/execution" > "$temp/stack-result"
cmp "$temp/e" "$temp/stack-result"
for edit in '.seen[0]=1' '.seen|=.[1:]' '.calls=[]'; do
    jq "$edit" "$temp/execution" > "$temp/bad"
    if "$bin" linked-stack "$temp/bounded" "$temp/bad" > "$temp/partial" 2>/dev/null ||
       [ -s "$temp/partial" ]; then exit 1; fi
done
head -n1 "$temp/a" | jq -e '. == {bl:2483033935,pc:17916,target:41784,distinct_path_guards:6}' >/dev/null
head -n1 "$temp/b" | jq -e '. == {bl:2483033719,pc:18780,callee:41784,caller_stack:-96,selected_guards:10}' >/dev/null
head -n1 "$temp/c" | jq -e '. == {address:18552,instructions:83,paths:35}' >/dev/null
jq -e '. == {caller:96,bounded_header:64,read_word:0,crc:32,maximum:160}' "$temp/e" >/dev/null
test "$(tail -n+2 "$temp/a" | digest)" = 528a8e6e0bb09da5ecf296b95d5b3fb3e97776baa7a42e9b8cc5b6e2652fa4a7
test "$(tail -n+2 "$temp/b" | digest)" = 5334317929ff48985de53c73fcdb3bf46005fd8d1753a1882a087d671271afad
test "$(tail -n+2 "$temp/c" | digest)" = d370db157130e476bcadae16244908f6e7f9918e965dbf2fe8d2a1333a07e926
test "$(digest < "$temp/d")" = 5d10b8e7aaca01b633460cf00965d99b62e5079c0aa5b0c8c5293c2bdd617251

refuse_trace() {
    jq "$3" "$temp/$2" > "$temp/change"
    reject "$1" "$temp/change"
}
for edit in '.bl+=1' '.events[0][1]=["header","word"]' '.events[0][2][2][2]="n"' \
            '.events[1][1]=["unexpected"]' '.lines[91][2]="wireCRC"' '.roots[1]=["pd"]'; do
    refuse_trace crc-writer writer "$edit"
done
for edit in '.pc+=4' '.bl=1' '.target+=4' '.events[1][2][1]=-64' '.events[2][2][2][1]="v99"' \
            '.roots[0][2]="idsc"' '.events=[]'; do
    refuse_trace crc-reader reader "$edit"
done
for edit in '.seen[0][0]="other"' 'del(.seen[1])' '.paths=0' '.roots[0][0]="sdsc"'; do
    refuse_trace open-result observed "$edit"
done
refuse_trace open-calls calls '.roots[0][0]="result"'
for edit in '.seen[2][1]=1' '.targets=[]' '.read_word+=4' '.code[3]+=1' '.code[57]+=1' '.code[68]+=1'; do
    refuse_trace open-stack stack "$edit"
done

for family in writer reader comparison; do
    jq --arg family "$family" '.controls.reader + .controls[$family]' "$trace" > "$temp/controls"
    "$bin" crc-controls "$temp/controls" > "$temp/edits"
    "$bin" crc-rejections "$temp/controls" > "$temp/report"
    jq '{entries:{"frame::seal_frame":{base,code},"frame::open_frame":{base,code}}}' \
        "$temp/controls" > "$temp/selection"
    jq '{family,site:(.base+12)}' "$temp/controls" > "$temp/request"
    jq '.errors' "$temp/controls" > "$temp/errors"
    "$bin" linked-controls "$temp/selection" "$temp/request" > "$temp/probes"
    jq -e --slurpfile expected "$temp/edits" '.edits==$expected[0]' "$temp/probes" >/dev/null
    if [ "$family" = comparison ]; then
        echo '[0,{"mutation_checks":6}]' > "$temp/header-report"
        "$bin" linked-controls "$temp/selection" "$temp/request" "$temp/errors" "$temp/header-report" > "$temp/replied"
        jq -e --slurpfile expected "$temp/report" \
            '.crc_comparisons==$expected[0] and .header_padding_and_output==6' "$temp/replied" >/dev/null
    else
        "$bin" linked-controls "$temp/selection" "$temp/request" "$temp/errors" > "$temp/replied"
        cmp "$temp/report" "$temp/replied"
    fi
    if "$bin" linked-controls "$temp/probes" "$temp/request" > "$temp/partial" 2>/dev/null ||
       [ -s "$temp/partial" ]; then exit 1; fi
    case "$family" in
        writer)
            jq -e '.source.pc==17904 and .branch.replacement==335544321 and length==4' "$temp/report" >/dev/null
            jq -e '.[2]==["size",17912,2853438434]' "$temp/edits" >/dev/null ;;
        reader)
            jq -e '.transfer.pc==18780 and .stack.pc==18552 and length==5' "$temp/report" >/dev/null
            jq -e '.[1]==["input_offset",18772,2333541089]' "$temp/edits" >/dev/null ;;
        comparison)
            jq -e '. == {positive:18784,empty:18828}' "$temp/report" >/dev/null
            jq -e '.[1]==["empty",18828,3944022719]' "$temp/edits" >/dev/null ;;
    esac
    refuse_trace crc-controls controls '.code=[]'
    refuse_trace crc-rejections controls '.errors[0]="unexpected mutation symbol"'
    refuse_trace crc-rejections controls 'del(.errors[0])'
done

jq -n '{image_sha256:"i",core:"c",ofuda:"o"} as $id |
    {ids:($id+{frame:"f",prepared:"p",native_frame:"n"}),frame:$id,
     prior:($id+{receipts:{native_frame:"n",headers:"h"},signed:{checked_core_sha256:"c"},frame_receipt_sha256:"f"})}' \
    > "$temp/ids"
"$bin" crc-inputs "$temp/ids" | jq -e '.signed.checked_core_sha256=="c" and .prepared_receipt_sha256=="p"' >/dev/null
"$bin" open-inputs "$temp/ids" | jq -e '.signed_headers_sha256=="h" and .crc_caller_sha256=="n"' >/dev/null
for edit in '.ids.core="stale"' '.frame.image_sha256="other"' '.prior.image_sha256="other"'; do
    refuse_trace crc-inputs ids "$edit"
    refuse_trace open-inputs ids "$edit"
done
refuse_trace crc-inputs ids '.prior.frame_receipt_sha256="other"'
refuse_trace open-inputs ids '.ids.native_frame="other"'
refuse_trace open-inputs ids '.prior.ofuda="stale"'
echo 'CRC caller transfers, reader stack, formatter slices and signed inputs passed'

# Exercise distinct concrete guards, geometry erasure and CRC extent selection.
jq -n '{bits:2,crc:200,vars:["x"],binders:"(x : Bool)",lines:[["v0",1,"!x"]],domain:"v0",
    geometry:[[1000,"tag",true]],paths:[range(9) | (1000+4*.) as $pc |
      [[[$pc,true]],[[$pc,"v0"]],"true",if .==0 then [[1100,200]] else [] end,7]]}' >"$temp/cases"
formatter() {
    "$bin" formatter "$1" "$here/FormatCases.lean.inc" \
        "$here/../literal_format_capacity.lean.inc" "$here/../literal_format_partition.lean.inc" \
        "$here/../../core_axioms.lean.inc"
}
formatter "$temp/cases" >"$temp/packet"
jq -e '.[0]=="FormatCases2" and (.[1]|length)==9 and .[1][0][4] and
    (.[1][1][4]|not) and .[2][0].cache_ready==2 and
    (.[5]|contains("namespace FormatCases2") and contains("def fixed8"))' "$temp/packet" >/dev/null
for edit in '.bits=4' '.roots=[]' 'del(.paths[0])' '.paths[0]=.paths[1]' '.geometry[0][2]=false' \
    '.paths[1][1][0][0]+=4' '.paths[1][4]=0'; do
    jq "$edit" "$temp/cases" >"$temp/changed"
    status=0
    formatter "$temp/changed" >"$temp/partial" 2>"$temp/error" || status=$?
    test "$status" = 1
    test ! -s "$temp/partial"
    test -s "$temp/error"
done
echo 'Checked all nine formatter declarations and rejected inconsistent projections.'
