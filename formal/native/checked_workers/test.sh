#!/bin/sh
# Exercise the worker interfaces without a Darwin linker or solver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/checked-workers.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    tool=$work/target/debug/checked_workers
elif [ "$#" = 1 ]; then
    tool=$(realpath "$1")
else
    echo 'usage: test.sh [CHECKER]' >&2
    exit 2
fi
cd "$work"
refuse() {
    if "$tool" "$@" >partial 2>errors || [ -s partial ] || [ ! -s errors ]; then
        echo "unexpected output for $1" >&2
        exit 1
    fi
}
refuse unknown
# Entry, slice and array projections.
echo '{"entry":0,"fns":[{"name":{"module":"main","name":"main"},"params":[],"effects":[],"ret":"Unit","requires":[]}]}' >core
echo '[[0,16,4,2]]' >ranges
echo '[[16,"0102"]]' >entry-code
echo 16 >entry-export
"$tool" adapter >facts
printf '\001\002' | cmp -s - adapter.bin
jq -e '.entry==0 and .address==16 and .export==16 and .function.name.name=="main"' facts >/dev/null
"$tool" leaves >facts
jq -e '.[0][:4]==[0,16,4,2] and .[0][4].name.name=="main"' facts >/dev/null
echo '[[1,16,4,2]]' >ranges
refuse leaves
echo '{"entries":{"payload::put_span":{"base":4,"code":[8]},"payload::put_prefix":{"base":12}}}' >span
echo '{"imports":[[24,"_memcpy"],[32,"_memmove"]]}' >linkage
"$tool" span >put
jq -e '.target==12 and .memcpy==[24] and .code==[8]' put >/dev/null
echo 11 >put-count
echo '{"payload::write_bytes":9}' >span-counts
"$tool" span-counts >result
jq -e '.=={"payload::put_span":11,"payload::write_bytes":9}' result >/dev/null
echo '{"entries":{"payload::read_array":{"code":[1]},"payload::write_array":{"code":[2],"base":64},"encoder::write_array":{"code":[3,4]}}}' >array
"$tool" array
jq -e '.target==64 and .module=="encoder"' call-path >/dev/null
echo '[[],[0]]' >read-rows
cp read-rows write-rows
echo '[[0],[]]' >call-rows
refuse array-rows
echo '[[0,0],[]]' >call-rows
refuse array-rows
echo '[[0,4],[]]' >call-rows
"$tool" array-rows >result
jq -e '.["encoder::write_array"]==2' result >/dev/null
echo '{"rows":{"payload::read_bytes":2,"payload::read_field":3},"wrappers":{"payload::read_bytes":["--dense",{"base":8}],"payload::read_field":["--wrapper",{"base":4}]}}' >collection-plan
"$tool" collection
jq -se '.[0].base==8 and .[1].base==4' dense wrapper >/dev/null
echo 2 >dense-count
echo 4 >wrapper-count
refuse collection-rows
echo 3 >wrapper-count
"$tool" collection-rows >result
jq -e '.["payload::read_field"]==3' result >/dev/null

# A checked observation for each family, with no claim of actual replay.
echo 'image bytes' >image
echo '{"capabilities":{"granted":[],"reachable":[],"used":[]},"definitions":"def"}' >ofuda
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }
jq -n --arg image "$(digest image)" --arg core "$(digest core)" \
    '{image_sha256:$image,core_sha256:$core,entries:[{"name":"frame::write_word"},{"name":"frame::read_word"},
    {"name":"payload::array_stride"},{"name":"payload::write_signed"},{"name":"payload::read_word"}]}' >scalar
"$tool" scalar >core-arm64
cp image original
echo 'changed' >image
refuse scalar
mv original image
cp ofuda original
echo '{"capabilities":{"used":["fs"]}}' >ofuda
refuse scalar
mv original ofuda
[ "$("$tool" reader)" = false ]
echo '{"payload::put_prefix":57,"payload::varint_width":11,"text::write":64}' >length-write
for key in sha-padding closed-unit sha-initial sha-compress sha-update sha-final sha-digest sha-tests closed-core frame-closed package-closed; do
    echo '[]' >"$key"
done
echo '{"text::assign":10}' >text-object
echo '{"name":"text::copy"}' >text-copy
echo '{"prefix_crc":11}' >crc16
echo '{"simdutf8::valid_utf8":2,"simdutf8::utf8_words":31}' >utf8
echo '{"payload::get_prefix":26}' >length-read
echo '{"payload::get_span":43}' >collection-calls
echo '{"payload::read_result":1}' >tagged-read
echo '{"payload::put_span":2}' >span-calls
echo '{"payload::write_array":3}' >arrays
echo '{"encoder::write_signed":4}' >encoder-calls
echo '{"name":"payload::copy"}' >payload-copy
"$tool" sha >available
jq -e '.==sort and index("literal::prefix_crc")!=null' available >/dev/null
cp utf8 original
echo '{}' >utf8
refuse sha
mv original utf8
echo '{"name":"frame::crc64_xz"}' >crc64
echo '{"name":"frame::write_header"}' >header-write
echo '{"name":"frame::seal_frame"}' >seal_frame
echo '{"name":"frame::write_frame"}' >write_frame
echo '{"encoder::begin":6}' >field-marks
echo '{"name":"frame::inspect_header"}' >inspect_header
echo '{"name":"frame::open_frame"}' >open_frame
"$tool" closed >loans
jq -e 'index("frame::open_frame")!=null' loans >/dev/null
"$tool" frames >summary
jq -e '.["frame::write_word"] and .["frame::crc64_xz"]' summary >/dev/null
echo '["frame-closed","literal-io","literal-cache"]' >plan
echo '{"name":"literal::parse"}' >parse
echo '{"name":"literal::format"}' >format
echo '{"words":42}' >literal-cache
"$tool" fixtures >results
jq -e '.["literal-io"][1] | .cache_helper_total and .cache_helper.words==42' results >/dev/null
echo '{"ofuda_definitions":"def"}' >correspondence
echo '{"proof_directory":"proofs-abcdef","claims":7}' >diagnostics
for key in options blocks flow entry-adapter portable; do echo '{}' >"$key"; done
"$tool" finish >report
jq -e '.benchmark==null and .faults=={"claims":7} and (.results|length)==30 and
    .results.utf8[1].domain=="valid span bounds" and .results.crc16[0].domain=="valid slice and end ≤ length"' report >/dev/null
cp correspondence original
echo '{"ofuda_definitions":"other"}' >correspondence
refuse finish
mv original correspondence
echo '{"benchmark-image":"encoder","benchmark-log":"log"}' >options
echo '{}' >timed-frame
echo '{}' >preflight
echo '{"cases":10}' >timings
echo '{"whole_routine_words":11,"function_bytes":44}' >timed-crc
refuse finish
echo '{"payload::put_prefix":57,"payload::varint_width":11,"text::write":64,"benchmark::put_prefix":22}' >length-write
"$tool" finish >timed
jq -e '.benchmark.prefix_writer.reachable_words==22 and .benchmark.timings.cases==10 and
    (.results["length-write"] | length)==3' timed >/dev/null
echo '{"whole_routine_words":11,"function_bytes":40}' >timed-crc
refuse finish
echo 'checked linked observation packets, callee dependencies and timed proof joins'
