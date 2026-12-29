#!/bin/sh
# Check the proof dependency fixed point and the machine call frontier
# independently. The synthetic addresses are 0x100, 0x104, 0x108 and 0x10c.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/inventory.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker="$tmp/target/debug/inventory"
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
record() {
    printf '%b\001\000\000\000\000\000\000' "$1"
    printf '\004\000\000\000\000\000\000\000'
    printf '%b\000\000\000\000\000\000\000%b' "$2" "$3"
}
# a calls a helper which tail-calls b. c directly calls b.
{
    record '\0000' '\0001' '\0001\0000\0000\0224'
    record '\0004' '\0000' '\0001\0000\0000\0024'
    record '\0010' '\0001' '\0300\0003\0137\0326'
    record '\0014' '\0001' '\0377\0377\0377\0227'
} > code
[ "$(wc -c < code)" -eq 112 ]
digest=$(printf '\001\000\000\224' | shasum -a 256 | cut -d ' ' -f 1)
cat > good <<JSON
{"entries":[[7,"m::a"],null,[5,"m::b"],[1,"m::c"]],
 "groups":[[{"name":"m::a","id":7,"address":256,"bytes":4,"machine_sha256":"$digest",
             "requires_entries":["m::b"],"assumes":["certified m::b","Darwin memcpy"]},
            {"name":"m::b","assumes":["m::a"]},
            {"name":"m::c","assumes":["certified m::a"]}],
           [{"name":"m::b","anchor":true}]]}
JSON
echo '[[[0,2],[2,0],[3,0],[2]],[[2],[],[],[2]]]' > expected
"$checker" good code > result
diff -u expected result
echo '{"entries":[[7,"m::a"],null,[5,"m::b"],[1,"m::c"]],"groups":[]}' > partial
"$checker" partial code | grep -Fx '[[],[[2],[],[],[2]]]' >/dev/null
refuse() {
    if "$checker" "$1" "$2" > out 2> err || [ -s out ]; then
        echo "inventory accepted $3 or published a partial result" >&2
        exit 1
    fi
}
for edit in 's/7,"m::a"/7,"m::b"/' 's/7,"m::a"/5,"m::a"/' 's/null/[4,"m::d"]/' \
    's/"id":7/"id":0/' 's/"address":256/"address":257/' 's/"bytes":4/"bytes":3/' \
    's/"name":"m::c"/"name":"m::b"/' 's/"name":"m::c"/"name":"m::z"/' \
    's/"anchor":true/"checker":"extra"/' 's/"anchor":true/"requires_entries":["m::a"]/' \
    's/"anchor":true/"requires_entries":["m::z"]/' 's/"anchor":true/"requires_entries":4/' \
    's/"anchor":true/"requires_entries":[4]/' 's/certified m::a/certified m::z/' \
    "s/$digest/bad/"; do
    sed "$edit" good > bad
    if cmp -s bad good; then echo "ineffective mutation $edit" >&2; exit 1; fi
    refuse bad code "$edit"
done
head -c 111 code > truncated
refuse good truncated truncation
# The helper branches back to a, forming a linked cycle.
{ head -c 52 code; printf '\377\377\377\027'; tail -c 56 code; } > cycle
refuse good cycle cycle

# The ranges point straight at the code in the same fixture, bypassing
# the headers. Core slots are ordered independently of function starts.
cat > linked.json <<JSON
{"functions":[[256,24,4],[260,52,4],[264,80,4],[268,108,4]],
 "fns":[{"module":"m","name":"c"},null,{"module":"m","name":"b"},{"module":"m","name":"a"}],
 "bound":[[0,268],[2,264],[3,256]],
 "labels":["first","empty","second"],
 "groups":[[{"name":"m::a","id":3,"address":256,"bytes":4,"machine_sha256":"$digest",
             "requires_entries":["m::c","m::b"],"assumes":["certified m::b","Darwin memcpy"]},
            {"name":"m::b","assumes":["m::a"]},
            {"name":"m::c","extra":{"number":18446744073709551617}}],
           [],[{"name":"m::b","anchor":true}]]}
JSON
cat > full <<JSON
[{"m::a":[{"address":256,"assumes":["certified m::b","Darwin memcpy"],"bytes":4,"id":3,"machine_sha256":"$digest","name":"m::a","checker":"first","requires_entries":["m::b","m::c"]}],"m::b":[{"assumes":["m::a"],"name":"m::b","checker":"first","requires_entries":["m::a"]},{"anchor":true,"name":"m::b","checker":"second","requires_entries":[]}],"m::c":[{"extra":{"number":18446744073709551617},"name":"m::c","checker":"first","requires_entries":[]}]},{"m::a":["m::b"],"m::b":[],"m::c":["m::b"]}]
JSON
"$checker" linked linked.json code > result
diff -u full result
for edit in 's/0,268/0,269/' 's/0,268/2,268/' 's/2,264/2,256/' \
    's/,\[3,256\]//' 's/108,4/109,4/' 's/52,4/25,4/' 's/260,52,4/260/' \
    's/"empty","second"/"empty"/' 's/"second"/"first"/' \
    's/"anchor":true/"requires_entries":["m::a"]/' 's/"id":3/"id":4/' \
    's/"anchor":true/"checker":false/' 's/"anchor":true/"anchor":true,"anchor":1/'; do
    sed "$edit" linked.json > bad
    if cmp -s bad linked.json; then echo "ineffective mutation $edit" >&2; exit 1; fi
    if "$checker" linked bad code > out 2> err || [ -s out ]; then
        echo "linked inventory accepted $edit or published a partial result" >&2
        exit 1
    fi
done
echo 'inventory identity, dependency and machine graph checks passed'

# The same checked rows feed the linked coverage report. The Core order
# is c, b, a, with an intrinsic in slot 1 and one native helper.
image=$(shasum -a 256 code | cut -d ' ' -f1)
cat > details <<JSON
{"source":{"source_certificate":"test-ofuda","canonical_core":"test-core"},
 "flags":[[true,false],[false,false],[true,true],[false,true]],
 "flow":{"image_sha256":"$image","counts":{"edges":2},
         "routines":[{"reachable":4,"max_internal_stack_bytes":16,"max_nested_internal_calls":2},
                     {"reachable":2,"max_internal_stack_bytes":32,"max_nested_internal_calls":1}]},
 "blocks":{"ranges":[1,2]},"benchmark":null}
JSON
"$checker" coverage linked.json code details > all
jq -e --arg digest "$digest" --arg image "$image" '
    .states == {"checked on stated domain":3} and
    .whole_package_functional_refinement == false and
    (.open_properties | length) == 2 and .benchmark_machine_proofs == null and
    .image_sha256 == $image and .source_certificate == "test-ofuda" and .core == "test-core" and
    .crc64_instruction_ranges == {"ranges":[1,2]} and
    .control_and_stack == {routines:2, reachable_words:6, counts:{edges:2},
                           max_internal_stack_bytes:32, max_nested_internal_calls:2} and
    (.core_entries|map(.id)) == [0,2,3] and
    (.core_entries|map(.address)) == [268,264,256] and
    (.core_entries|map(.test)) == [false,true,true] and
    (.core_entries|map(.public)) == [true,true,false] and
    .core_entries[2].machine_sha256 == $digest and
    .core_entries[2].normal_return[0].requires_entries == ["m::b","m::c"] and
    all(.core_entries[]; .unchecked_linked_core_callees==[])' all >/dev/null
jq '.groups=[[],[],[]]' linked.json > empty
"$checker" coverage empty code details > none
jq -e '.states == {open:3} and all(.core_entries[]; .normal_return==null and
       .unchecked_linked_core_callees==.linked_core_callees)' none >/dev/null
jq '.groups=[[{"name":"m::a"}],[],[]]' linked.json > one
"$checker" coverage one code details > subset
jq -e '.states == {open:2,"checked on stated domain":1} and
       .core_entries[2].unchecked_linked_core_callees == ["m::b"]' subset >/dev/null
for edit in '.flow.image_sha256="wrong"' '.flow.routines=[]' 'del(.flow.routines[1].reachable)' \
    '.flow.routines[0].reachable=-1' '.flags[1][0]=1' '.flags+=[[true,false]]' \
    'del(.flags[3])' 'del(.source.canonical_core)' 'del(.blocks)'; do
    jq "$edit" details > changed
    if "$checker" coverage linked.json code changed >partial 2>error || [ -s partial ]; then
        echo "invalid coverage accepted for $edit" >&2
        exit 1
    fi
done
echo 'Checked full, partial and open entry coverage and rejected changed report inputs.'

# Add two more helper ranges to the same call graph. The label of the
# formatter proof matters even if a different group proves the entry.
cp code image
printf '\300\003\137\326\300\003\137\326' >> image
printf 'test artifact\n' > artifact
digest_of() { shasum -a 256 "$1" | cut -d ' ' -f1; }
core=$(digest_of artifact)
canonical=$( { printf 'makoto.core.v1\000'; cat artifact; } | shasum -a 256 | cut -d ' ' -f1)
pin=$(digest_of image)
jq '.functions += [[272,112,4],[276,116,4]] |
    .fns[3] = {"module":"literal","name":"format"} |
    .groups = [[{"name":"literal::format","cache_helper_total":true,"cache_helper":{"symbol":"cache"}},
                {"name":"m::b"},{"name":"m::c"}],[],[]] |
    .labels[0] = "literal-io"' linked.json > packet
jq --arg core "$core" --arg canonical "sha256:$canonical" --arg image "$pin" '
    .flow.image_sha256=$image |
    .source={source_certificate:("sha256:"+$image), canonical_core:$canonical} |
    .adapter={symbol:"entry"} | .blocks.symbol="crc" |
    .portable={image_sha256:$image, core_sha256:$core, source_certificate:.source.source_certificate} |
    .faults={core:$canonical, image_sha256:$image, source_certificate:.source.source_certificate,
             blocks:[1],nested:{blocks:[2]}} |
    .symbols=[[276,"entry"],[256,"concrete"],[260,"cache"],[272,"crc"]] |
    .fn_names=["c","intrinsic","b","format"] | .obligations={count:3}' details > receipt
"$checker" suite packet image receipt artifact > suite
jq -e '.all_core_entries_checked and (.whole_package_functional_refinement|not)
    and .unreachable_intrinsics==["intrinsic"] and .entry_adapter.symbol=="entry"
    and .source_obligations=={count:3} and .saniwa_native_a2.source_certificate==.source_certificate
    and (.fault_diagnostics|has("blocks")|not) and .fault_diagnostics.nested.blocks==[2]
    and (.compiler_generated_routines|map(.address))==[260,272,276]
    and (.compiler_generated_routines|map(.symbol))==["cache","crc","entry"]' suite >/dev/null
jq 'del(.groups[0][2])' packet > partial_proofs
"$checker" suite partial_proofs image receipt artifact > partial_suite
jq -e '(.all_core_entries_checked|not) and .states.open==1' partial_suite >/dev/null
bad_suite() {
    if "$checker" suite "$1" image "$2" "$3" >output 2>error || [ -s output ]; then
        echo "accepted changed suite inputs $4" >&2
        exit 1
    fi
}
for edit in '.portable.image_sha256="z"' '.portable.core_sha256="z"' '.portable.source_certificate="z"' \
            '.faults.image_sha256="z"' '.faults.core="z"' '.faults.source_certificate="z"' \
            '.adapter.symbol="missing"' '.blocks.symbol="cache"' '.symbols += [[272,"other"]]' \
            'del(.symbols[0])' 'del(.fn_names[0])' 'del(.obligations)'; do
    jq "$edit" receipt > changed
    bad_suite packet changed artifact "$edit"
done
for edit in '.groups[0][0].cache_helper_total=false' '.groups[0][0].cache_helper.symbol="wrong"' \
            '.labels[0]="other"'; do
    jq "$edit" packet > changed
    bad_suite changed receipt artifact "$edit"
done
bad_suite packet receipt image 'changed artifact'
echo 'Checked compiler helpers, A2 and diagnostic identities and rejected changed evidence.'
