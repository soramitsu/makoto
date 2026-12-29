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
check sha true '{"functions":["sha512::rotate_right","sha2::x","sha256::y"],"rows":[{"name":"sha2::x","requires_entries":[]},{"name":"sha256::y","requires_entries":["sha2::x"]}]}'
check sha reject '{"functions":["sha2::x","sha256::y"],"rows":[{"name":"sha2::x","requires_entries":["sha256::y"]},{"name":"sha256::y","requires_entries":[]}]}'
check sha reject '{"functions":["sha2::x"],"rows":[]}'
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
echo "Release effect group checks passed"
