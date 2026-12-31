#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/effect_groups
else
    bin=$1
fi

check() {
    mode=$1 expected=$2
    printf '%s\n' "$3" > "$temp/observed"
    shift 3
    if "$bin" "$mode" "$temp/observed" "$@" >"$temp/actual" 2>"$temp/errors"; then
        printf %s "$expected" > "$temp/expected"
        cmp "$temp/actual" "$temp/expected"
    else
        test "$expected" = reject && test ! -s "$temp/actual" || {
            cat "$temp/errors" >&2
            exit 1
        }
    fi
}

check selection true '{"expected":["a","b"],"actual":["b","a"]}'
check selection reject '{"expected":["a","b"],"actual":["b","b"]}'
check crc16 '[{"name":"literal::prefix_crc","reachable_words":8,"requires_entries":[]},{"name":"literal::checksum","reachable_words":2,"requires_entries":["literal::prefix_crc"]}]' '{"checksum":2,"prefix_crc":8}'
check crc16 reject '{"checksum":2}'
check crc16 reject '{"checksum":2,"prefix_crc":0}'
txt='{"utf8":{"simdutf8::valid_utf8":4,"payload::valid_utf8":1,"simdutf8::utf8_words":7},"copies":[{"name":"text::copy","id":8},{"name":"payload::copy_bytes","id":9}],"object":{"text::empty":2,"text::assign":3}}'
check text '[{"name":"simdutf8::valid_utf8","reachable_words":4,"domain":"valid slice descriptors","requires_entries":[]},{"name":"payload::valid_utf8","reachable_words":1,"domain":"valid slice descriptors","requires_entries":["simdutf8::valid_utf8"]},{"name":"simdutf8::utf8_words","reachable_words":7,"domain":"valid span bounds","requires_entries":[]},{"id":8,"name":"text::copy"},{"id":9,"name":"payload::copy_bytes"},{"name":"text::empty","reachable_words":2,"requires_entries":[]},{"name":"text::assign","reachable_words":3,"requires_entries":["simdutf8::valid_utf8"]}]' "$txt"
check text reject "$(echo "$txt" | jq -c '.copies |= reverse')"
check text reject "$(echo "$txt" | jq -c 'del(.object["text::assign"])')"
printf abc >"$temp/problem.cnf"
list=$(jq -nc --arg file "$temp/problem.cnf" '[[$file,"first"],[$file,"second"]]')
check witnesses '{"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad":"first"}' "$list"
check witnesses '{}' '[]'
check witnesses reject '[["","missing"]]'

# Candidate selection follows path components, ignoring unpaired inputs.
# Exercise spaces and line breaks in a directory and an existing link.
archive=$temp/witnesses
first="$archive/a/with space
and newline"
second="$archive/a-x"
mkdir -p "$first" "$second" "$archive/incomplete" "$archive/other"
for dir in "$second" "$first"; do
    printf abc >"$dir/problem.cnf"
    : >"$dir/refutation.lrat"
done
printf other >"$archive/incomplete/problem.cnf"
: >"$archive/other/refutation.lrat"
key=ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
MAKOTO_EFFECT_GROUPS=$bin bash "$here/witnesses.sh" "$archive" "$temp/by-digest"
test "$(readlink "$temp/by-digest/$key")" = "$(cd "$first" && pwd -P)"
test "$(find "$temp/by-digest" -type l | wc -l)" -eq 1
mkdir "$temp/existing"
ln -s "$second" "$temp/existing/$key"
MAKOTO_EFFECT_GROUPS=$bin bash "$here/witnesses.sh" "$archive" "$temp/existing"
test "$(readlink "$temp/existing/$key")" = "$second"

# A finished archive holds large proofs compressed. Index a folder with no
# raw copy, then replay it through the SAT adapter.
packed=$temp/packed/proofs-a/Entry
mkdir -p "$packed" "$temp/packed/unpaired" "$temp/packed/misnamed" "$temp/replayed"
printf packed >"$packed/problem.cnf"
printf packed >"$temp/packed/misnamed/problem.cnf"
: >"$temp/packed/misnamed/refutation.lrat.gz.1"
awk 'BEGIN { for (i = 9; i < 9009; i++) print i, i - 1, 0, i - 1, i - 5, 0 }' >"$temp/proof"
cp "$temp/proof" "$packed/refutation.lrat"
sh "$here/../../proof_store.sh" pack "$temp/packed"
test ! -e "$packed/refutation.lrat"
cp "$packed/refutation.lrat.gz" "$temp/packed/unpaired/"
MAKOTO_EFFECT_GROUPS=$bin bash "$here/witnesses.sh" "$temp/packed" "$temp/compressed"
test "$(find "$temp/compressed" -type l | wc -l)" -eq 1
set -- "$temp/compressed"/*
test "$(readlink "$1")" = "$(cd "$packed" && pwd -P)"
status=0
env -u MAKOTO_CORE_REPLAY_DIR MAKOTO_CORE_WITNESS_INDEX="$temp/compressed" MAKOTO_CORE_LRAT_DIR="$temp/replayed" \
    sh "$here/../../core_lrat.sh" "$packed/problem.cnf" "$temp/result" >/dev/null || status=$?
test "$status" -eq 20
cmp "$temp/proof" "$temp/result"
cmp "$temp/proof" "$temp/replayed/refutation.lrat"

printf '/partial/problem.cnf' >"$temp/fragment"
if "$bin" witness-paths "$temp/fragment" >"$temp/actual" 2>"$temp/errors"; then exit 1; fi
test ! -s "$temp/actual"


check sha true '{"functions":["sha512::rotate_right","sha2::x","sha256::y"],"rows":[{"name":"sha2::x","requires_entries":[]},{"name":"sha256::y","requires_entries":["sha2::x"]}]}'
check sha reject '{"functions":["sha2::x","sha256::y"],"rows":[{"name":"sha2::x","requires_entries":["sha256::y"]},{"name":"sha256::y","requires_entries":[]}]}'
check sha reject '{"functions":["sha2::x"],"rows":[]}'
printf '%s' '{"fns":[{"name":{"module":"sha256","name":"y"}},{"name":{"module":"sha2","name":"x"}}]}' >"$temp/sha-core"
valid='[{"name":"sha2::x"},{"name":"sha256::y","requires_entries":["sha2::x"]}]'
check sha-prefix '["sha2::x","sha256::y"]' "$valid"
check sha-prefix reject '[{"name":"sha2::x","requires_entries":["sha256::y"]}]'
check sha-prefix reject '[{"name":"sha2::x"},{"name":"sha2::x"}]'
check sha-all "$valid" "$valid" "$temp/sha-core"
check sha-all reject '[{"name":"sha2::x"}]' "$temp/sha-core"
check sha-all reject "$valid" /dev/null
check sha-all reject "$valid" "$temp/sha-core" extra
check fixtures '["literal::x","literal::y","literal::z"]' '["literal::x","fn","literal::y","literal::z"]'
check fixtures reject '["literal::x","literal::y"]'
check units '["name","main::main","payload::boolean_and_character_payloads","payload::signed_and_nonzero_payloads","encoder::unfinished_fields_and_failed_writes_cannot_seal"]' '["literal::x","name"]'
lit='{"operations":["literal::format"],"controls":2,"fixtures":["literal::literal_roundtrip_and_capacity","b","c"],"closed":[["literal::literal_roundtrip_and_capacity",false],["b",false],["c",false]]}'
check literals '[{"requires_entries":["literal::prefix_crc","simdutf8::valid_utf8"],"cache_helper_total":true},{"mutation_checks":1},{},{}]' "$lit"
check literals reject "$(echo "$lit" | sed 's/false/true/')"
check literals reject "$(echo "$lit" | sed 's/:2,/:1,/')"
frames='{"images":["a","a","a"],"functions":["frame::read_word","frame::inspect_header_bounded"],"rows":[{"name":"frame::inspect_header_bounded","assumes":["crc","Darwin bzero contract","write_word","certified frame::read_word"]}]}'
check frames '[{"requires_entries":["frame::read_word","frame::write_word"],"requires_helpers":["_mk_crc64_xz_copy"]}]' "$frames"
check frames reject "$(echo "$frames" | sed 's/"a"/"b"/')"

# Rebuild the rows from the actual shape of the streaming header, CRC
# range and source-bridge receipts. Preserve all independent proof fields.
basic='{"fns":[{"name":{"module":"frame","name":"open_frame"}}]}'
extended=$(printf %s "$basic" |jq '.fns += (["inspect_header","inspect_header_bounded","range"]|map({name:{module:"frame",name:.}}))')
check frame-mode basic "$basic"
check frame-mode streaming "$extended"
printf %s "$extended" >"$temp/extended"
printf %s '[{"name":"frame::open_frame","assumes":["write_word"],"proof":"p"}]' >"$temp/open"
: >"$temp/empty"
check frame-report '[{"assumes":["write_word"],"name":"frame::open_frame","proof":"p","requires_entries":["frame::write_word"]}]' \
    "$basic" "$temp/open" "$temp/empty" "$temp/empty"
echo '[{"image_sha256":"a","domain":"window","reachable_header_words":3},
       {"image_sha256":"a","domain":"range","start":160,"name":"frame::range"},
       {"image_sha256":"a","theorem":"Bridge.t"}]' >"$temp/stream"
echo '{"functions":[[160,0,20]]}' >"$temp/functions"
"$bin" frame-report "$temp/extended" "$temp/open" "$temp/stream" "$temp/functions" >"$temp/streaming"
jq -e 'length==4 and .[0].proof=="p" and .[1].reachable_words==2 and
       .[1].requires_entries==["frame::inspect_header_bounded"] and
       .[2].requires_entries==["frame::read_word"] and .[2].reachable_words==3 and
       .[3].theorem=="Bridge.t" and .[3].reachable_words==5 and .[3].requires_entries==[]' \
    "$temp/streaming" >/dev/null
check frame-report reject "$basic" "$temp/open" "$temp/stream" "$temp/functions"
check frame-report reject "$extended" "$temp/open" "$temp/empty" "$temp/empty"
for mutation in '.[1].start+=4' '.[2].image_sha256="changed"' 'del(.[2].theorem)' \
                '.[1].name="frame::open_frame"' 'del(.[0])'; do
    jq "$mutation" "$temp/stream" >"$temp/change"
    check frame-report reject "$extended" "$temp/open" "$temp/change" "$temp/functions"
done

# A tail branch, imported call, backward call, and return.
printf '\001\000\000\024\003\000\000\224\376\377\377\227\300\003\137\326' > "$temp/code"
obs='{"available":[],"pending":[["a",1],["b",1],["c",1],["d",1]],"routines":[["_memcpy",4112,0],["a",4096,4],["b",4100,8],["c",4104,12],["d",4108,16]]}'
check containers '[{"name":"b","reachable_words":1,"requires_entries":[],"linked_imports":["_memcpy"],"requires_imports":["_memcpy"]},{"name":"d","reachable_words":1,"requires_entries":[]},{"name":"a","reachable_words":1,"requires_entries":["b"]},{"name":"c","reachable_words":1,"requires_entries":["a"]}]' "$obs" "$temp/code"
check containers reject "$(echo "$obs" | sed 's/_memcpy/_exit/')" "$temp/code"
check containers reject "$(echo "$obs" | sed 's/4112/4116/')" "$temp/code"
check containers reject "$(echo "$obs" | sed 's/\["b",1\],//')" "$temp/code"
printf '\001\000\000\024\377\377\377\027' > "$temp/loop"
check containers reject '{"available":[],"pending":[["a",1],["b",1]],"routines":[["a",4096,4],["b",4100,8]]}' "$temp/loop"
entries=$(awk 'BEGIN { for (i=1;i<39;i++) printf "\"%d\",", i }')
check complete true "[$entries\"39\"]"
check complete reject "[$entries\"1\"]"

# Seven linked observations with an import stub and 39 entries. The last
# group arrives in numeric order, which differs from sorted symbol order.
jq -nc '{available:["simdutf8::valid_utf8"],groups:[
  {"payload::writer":1},{"payload::get_prefix":1},
  {"payload::put_span":1,"text::write":1},{"payload::array":1},
  {"collections::span":1},{"payload::tagged":1},
  ([range(32) | {key:("payload::fn"+tostring),value:1}]|from_entries)
]}' >"$temp/request"
jq '{fns:[.groups[]|keys_unsorted[]|split("::")|{name:{module:.[0],name:.[1]}}]}' "$temp/request" >"$temp/core"
jq -nc '[range(39) | [.,4096+4*.,4*.,4]]' >"$temp/ranges"
echo '{"imports":[[4252,"_memcpy"]]}' >"$temp/links"
awk 'BEGIN {printf "27000014"; for (i=1;i<39;i++) printf "c0035fd6"}' | xxd -r -p >"$temp/image"
linked() {
    "$bin" linked "$temp/request" "$temp/core" "$temp/ranges" "$temp/links" "$temp/image"
}
linked >"$temp/result"
jq -e --slurpfile d "$temp/request" 'map(.name)==[$d[0].groups[]|keys_unsorted[]] and
    .[0].linked_imports==["_memcpy"] and length==39' "$temp/result" >/dev/null
changed() {
    cp "$temp/$1" "$temp/prior"
    jq "$2" "$temp/prior" >"$temp/$1"
    if linked >"$temp/partial" 2>"$temp/err" || [ -s "$temp/partial" ]; then
        echo "accepted or published altered linked group $1" >&2
        exit 1
    fi
    grep -q 'invalid release effect observations' "$temp/err"
    mv "$temp/prior" "$temp/$1"
}
changed request '.available=[]'
changed request 'del(.groups[6]["payload::fn18"])'
changed request '.groups[6]["payload::writer"]=1'
changed request '.groups|=reverse'
changed core '.fns[2].name.name="writer"'
changed ranges '.[1][3]=2'
changed links '.imports[0][1]="_exit"'
# Decode the C adapter and the single-bit mutation in two Lean goals.
printf '1440' >"$temp/address"
printf '\000\000\200\122\300\003\137\326' >"$temp/unit"
model=$here/../progress.lean.inc
template=$here/../normal_effects.lean.inc
"$bin" adapter "$temp/address" "$temp/unit" "$model" "$template" >"$temp/adapter"
jq -e '((.[0] | contains("def raw : List Nat := [1384120320, 3596551104]")) and
        (.[0] | contains("run [1384120352, 3596551104]")) and
        (.[1].machine_sha256=="2f6110664dbd16b514a0c2c7c8326932a36e85d2f15b91e57ca76efd2c7a625a"))' "$temp/adapter" >/dev/null
printf '[[1440,"00008052c0035fd6"]]' >"$temp/linked-unit"
"$bin" adapter-image "$temp/linked-unit" "$model" "$template" | cmp "$temp/adapter" -
jq -ejr '.[0]' "$temp/adapter" >"$temp/generated"
"$bin" adapter-report "$temp/adapter" "$temp/generated" >"$temp/compiled"
jq -e --slurpfile observed "$temp/adapter" '.==$observed[0][1]' "$temp/compiled" >/dev/null
check adapter-image reject '[[1441,"00008052c0035fd6"]]' "$model" "$template"
check adapter-image reject '[[1440,"00008052"]]' "$model" "$template"
check adapter-image reject '[[1440,"00008052c0035fd6"],[1440,"00008052c0035fd6"]]' "$model" "$template"
check adapter-report reject "$(cat "$temp/adapter")" "$model"
check adapter reject 1441 "$temp/unit" "$model" "$template"
check adapter reject 1440 "$temp/code" "$model" "$template"
check adapter reject 1440 "$temp/unit" "$model" "$model"

# Remove the retained ABI entry and require an exact match on the other three.
helpers='{"crc":{"symbol":"crc"},"entries":{"_norito_generated_main":{}},"symbols":[[16,"crc"],[20,"reuse"],[28,"_norito_generated_main"]],"literals":[{"name":"literal::format","cache_helper_total":true,"cache_helper":{"symbol":"reuse","postcondition":"cache"}}]}'
printf '%s' "$helpers" >"$temp/helpers"
echo '{"bound":[[0,24]],"functions":[[16,0,4],[20,4,4],[24,8,4],[28,12,4]]}' >"$temp/table"
"$bin" generated "$temp/helpers" "$temp/table" "$temp/code" >"$temp/records"
jq -e 'map(.address)==[16,20,28] and .[1].property=="cache" and all(.[]; (.machine_sha256|length)==64)' "$temp/records" >/dev/null
for change in '.crc.symbol="unproved"' '.entries=[]' '.literals[0].cache_helper_total=false' '.symbols+=[[20,"alias"]]'; do
    check generated reject "$(jq "$change" "$temp/helpers")" "$temp/table" "$temp/code"
done
for change in '.bound=[]' '.functions[0][2]=20' '.functions|=reverse' '.functions[3][1]=16'; do
    jq "$change" "$temp/table" >"$temp/changed"
    check generated reject "$helpers" "$temp/changed" "$temp/code"
done

# Regenerate a small effect receipt. The fixture only tests the inventory
# and its replay identities. It makes no machine or source proof claim.
families='["core","encoder","crc64","crc16","text","sha","frames","literals","fields","containers","closed"]'
check families "$families" "$families"
expanded=$(echo "$families" | jq '.+["saniwa-a2"]|reverse')
check replay-families "$families" "$expanded"
check families reject "$expanded"
check replay-families reject "$(echo "$expanded" | jq '.[1]=.[0]')"
echo "$families" | jq 'map({key:.,value:[]})|from_entries | .core=[{"name":"p::f"}]' >"$temp/groups"
printf 'abc' >"$temp/image"
printf '{}\n' >"$temp/core"
printf '{"p::f":[{"requires_helpers":["crc"]}]}\n' >"$temp/proofs"
printf '{"p::f":[]}\n' >"$temp/calls"
printf '{}\n' >"$temp/pins"
jq -n --slurpfile groups "$temp/groups" '{
    groups:$groups[0], helper:{image_sha256:"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
    adapter:{symbol:"_norito_generated_main",machine_sha256:"h"},
    generated:[{symbol:"crc"},{symbol:"reuse"},{symbol:"_norito_generated_main",machine_sha256:"h"}]
}' >"$temp/index"
"$bin" index "$temp/index" "$temp/image" "$temp/core" "$temp/proofs" "$temp/calls" "$temp/pins" >"$temp/receipt"
jq -e '.core_entries==1 and .proof_families.core==1 and .whole_package_functional_refinement==false' "$temp/receipt" >/dev/null
jq --slurpfile r "$temp/receipt" '.previous=$r[0]' "$temp/index" >"$temp/resume"

# Bind groups in checker order, keeping null ordinals for intrinsics.
echo '{"fns":[{"intrinsic":"I"},{"intrinsic":null,"name":{"module":"p","name":"f"}}]}' >"$temp/program"
echo '{"entries":[[1,160]],"functions":[[160,0,4]],"symbols":[[160,"_f"]]}' >"$temp/meta"
"$bin" packet "$temp/groups" "$temp/program" "$temp/meta" >"$temp/packet"
jq -e --argjson labels "$families" '
    .labels==$labels and .bound==[[1,160]] and .functions==[[160,0,4]] and
    .groups[0]==[{name:"p::f"}] and (.groups|length)==11 and
    .fns==[null,{module:"p",name:"f"}]' "$temp/packet" >/dev/null
jq '.["saniwa-a2"]=[{}]' "$temp/groups" >"$temp/extra"
"$bin" replay-packet "$temp/extra" "$temp/program" "$temp/meta" | cmp "$temp/packet" -
check packet reject "$(cat "$temp/extra")" "$temp/program" "$temp/meta"
check packet reject "$(jq 'del(.core)' "$temp/groups")" "$temp/program" "$temp/meta"
check packet reject "$(jq '.crc16={}' "$temp/groups")" "$temp/program" "$temp/meta"

jq '.helper' "$temp/index" >"$temp/crc"
jq '.adapter' "$temp/index" >"$temp/adapter"
jq '.generated' "$temp/index" >"$temp/routines"
"$bin" helper-inputs "$temp/groups" "$temp/meta" "$temp/crc" "$temp/adapter" >"$temp/helpers"
jq -e '.entries=={_norito_generated_main:true} and .symbols==[[160,"_f"]] and
       .literals==[] and (.crc.image_sha256|length)==64' "$temp/helpers" >/dev/null
"$bin" request "$temp/groups" "$temp/crc" "$temp/adapter" "$temp/routines" "$temp/empty" >"$temp/assembled"
jq -e -s '.[0]==.[1]' "$temp/index" "$temp/assembled" >/dev/null
"$bin" request "$temp/groups" "$temp/crc" "$temp/adapter" "$temp/routines" "$temp/receipt" >"$temp/assembled"
jq -e -s '.[0]==.[1]' "$temp/resume" "$temp/assembled" >/dev/null
jq -s '.' "$temp/proofs" "$temp/calls" >"$temp/checked"
for name in proofs callees report; do
    case $name in
        proofs) input=checked; filter='.[0]' ;;
        callees) input=checked; filter='.[1]' ;;
        report) input=receipt; filter='.' ;;
    esac
    jq -aS "$filter" "$temp/$input" >"$temp/formatted"
    "$bin" "$name-file" "$temp/$input" | cmp "$temp/formatted" -
done
check index "$(cat "$temp/receipt")" "$(cat "$temp/resume")" "$temp/image" "$temp/core" "$temp/proofs" "$temp/calls" "$temp/pins"
for change in '.previous.core_sha256="x"' '.adapter.machine_sha256="y"' '.helper.image_sha256="z"' 'del(.groups.core)'; do
    check index reject "$(jq "$change" "$temp/resume")" "$temp/image" "$temp/core" "$temp/proofs" "$temp/calls" "$temp/pins"
done
for change in '.["p::f"]=[]' '.["p::f"][0].requires_helpers=["other"]'; do
    jq "$change" "$temp/proofs" >"$temp/bad-proofs"
    check index reject "$(cat "$temp/index")" "$temp/image" "$temp/core" "$temp/bad-proofs" "$temp/calls" "$temp/pins"
done
echo '{"p::f":["missing"]}' >"$temp/bad-calls"
check index reject "$(cat "$temp/index")" "$temp/image" "$temp/core" "$temp/proofs" "$temp/bad-calls" "$temp/pins"
jq -s '.' "$temp/proofs" "$temp/calls" >"$temp/checked"
"$bin" replay "$temp/receipt" "$temp/image" "$temp/core" "$temp/proofs" "$temp/calls" "$temp/checked" >"$temp/digest"
jq -e 'length==64' "$temp/digest" >/dev/null
jq '.[1]["p::f"]=["missing"]' "$temp/checked" >"$temp/changed"
check replay reject "$(cat "$temp/receipt")" "$temp/image" "$temp/core" "$temp/proofs" "$temp/calls" "$temp/changed"
check replay reject "$(cat "$temp/receipt")" "$temp/image" "$temp/core" "$temp/proofs" "$temp/bad-calls" "$temp/checked"

# Observe only the named effects while preserving the producer's row order
# and full-width integers. A changed identity or repeated row fails closed.
echo '{"entries":[{"name":"b","n":18446744073709551615},{"name":"a"}]}' >"$temp/scalar"
check checked-entries '[{"name":"b","n":18446744073709551615},{"name":"a"}]' '["a","b"]' "$temp/scalar"
check checked-entries reject '["b","b"]' "$temp/scalar"
check checked-entries reject '["a","x"]' "$temp/scalar"
echo '{"entries":[{"name":"a"},{"name":"a"}]}' >"$temp/scalar"
check checked-entries reject '["a","b"]' "$temp/scalar"
check test-names '["p::yes"]' '{"fns":[{"name":{"module":"p","name":"no"},"test":false},{"name":{"module":"p","name":"yes"},"test":true}]}'
check test-names reject '{"fns":[{"name":{"module":"p","name":"bad"}}]}'
lit=$(echo "$lit" | jq '{
    public:[{name:"literal::parse"},{name:"literal::format"}],
    helper:{symbol:"cache"}, fixtures:.fixtures,
    observed:{closed:(.fixtures|map({name:.,excluded_paths:[]})),controls:.controls}}')
echo "$lit" >"$temp/literal"
"$bin" literal-report "$temp/literal" >"$temp/checked"
jq -e 'length==5 and .[1].cache_helper.symbol=="cache" and .[1].cache_helper_total
    and .[2].mutation_checks==1' "$temp/checked" >/dev/null
for change in '.observed.closed[2].excluded_paths=["skip"]' '.observed.controls=0' 'del(.helper)'; do
    check literal-report reject "$(echo "$lit" | jq "$change")"
done

mkdir "$temp/rows"
for name in $(echo "$families" | jq -r '.[]'); do
    jq --arg n "$name" '.[$n]' "$temp/groups" >"$temp/rows/$name"
done
echo '[{"name":"p::g"}]' >"$temp/rows/containers"
echo '[{"name":"p::g"},{"name":"p::h"}]' >"$temp/rows/saniwa-a2"
echo '["p::f"]' | jq -cj . >"$temp/value"
"$bin" leaf-names "$temp" | cmp "$temp/value" -
printf '["p::f","p::g"]' >"$temp/value"
"$bin" unit-names "$temp" | cmp "$temp/value" -
printf '["p::f","p::g","p::h"]' >"$temp/value"
"$bin" unit-names "$temp" --portable | cmp "$temp/value" -
"$bin" groups "$temp" --portable >"$temp/all"
"$bin" portable-packet "$temp/all" "$temp/program" "$temp/meta" >"$temp/packet"
jq -e '.labels[2]=="saniwa-a2" and .groups[2][1].name=="p::h" and (.groups|length)==12' "$temp/packet" >/dev/null
check portable-packet reject "$(cat "$temp/groups")" "$temp/program" "$temp/meta"
echo '{"entries":["_norito_generated_main"]}' >"$temp/portable"
"$bin" portable-inputs "$temp/all" "$temp/meta" "$temp/crc" "$temp/portable" >"$temp/observed"
jq -e '.entries==["_norito_generated_main"]' "$temp/observed" >/dev/null
"$bin" groups "$temp" >"$temp/all"
jq -e 'length==11 and .containers[0].name=="p::g" and (has("saniwa-a2")|not)' "$temp/all" >/dev/null
jq -e '.checker=="core" and .entries[0].name=="p::f" and (.image_sha256|length)==64' "$temp/rows/core.json" >/dev/null
"$bin" publish "$temp/receipt" proofs-A >"$temp/public"
jq -e '.proof_directory=="proofs-A" and .core_entries==1' "$temp/public" >/dev/null
check publish reject "$(cat "$temp/receipt")" 'proofs-../out'
check publish reject "$(cat "$temp/receipt")" 'proofs-'
echo "Release effect group checks passed"
