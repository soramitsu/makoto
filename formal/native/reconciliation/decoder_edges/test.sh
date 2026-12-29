#!/bin/sh
# Check source and C indexing, execution targets, vector omissions and theorem order.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/decoder_edges
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid decoder edges'
}

cd "$dir"

cat >model <<'C'
unit zf();
unit zf()
{
}
C
test "$("$bin" index model)" = '{"zf":[11,24]}'
cat model model >ambiguous
reject index ambiguous
printf 'unit zf() {\n' >truncated
reject index truncated

printf '%s' '["src/example.sail"]' >files
cat >interface <<'SAIL'
instantiation sail_barrier with
  'barrier = Barrier
SAIL
cat >library <<'SAIL'
outcome sail_barrier : 'barrier -> unit
with
  'barrier : Type
= {
    impl emulator(_) = ()
}
SAIL
cat >decoder <<'SAIL'
function decode_az (x) = {
    execute_a()
}
SAIL
cat >example <<'SAIL'
function execute_a () = {
    ()
}
SAIL
cat decoder >>example
expect 6a95ea0960c62b107d2b9ff079401e4391f92923608349b0ed151f482d4c63fd sources files interface library example
cat example decoder >repeated
reject sources files interface library repeated
reject sources files library library example
reject sources files interface interface example

printf '%s' 'zdecode_azz' >key
printf '%s' 'zexecute_a(UNIT);' >call
test "$("$bin" direct key decoder call)" = '["zexecute_a",1,1]'
test "$("$bin" direct key decoder model)" = '["zexecute_a",1,0]'
cat call call >two
reject direct key decoder two
printf '%s' 'zexecute_b(UNIT);' >different
reject direct key decoder different

printf '%s' 'zdecode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert' >insert
cat >sail <<'SAIL'
if size > 3 then {
        throw(Error_Undefined())
    };
let 'esize = (8 << size);
SAIL
for size in 8 16 32 64 128 256; do
    for width in 64 128; do
        printf 'execute_ins(d, dst_index, %s, %s, n, src_index)\n' "$size" "$width" >>sail
        if [ "$size" -le 64 ]; then
            printf 'zexecute_ins(zd, zghz31, INT64_C(%s), INT64_C(%s), zn, zghz32)\n' "$size" "$width" >>c
        fi
    done
done
test "$("$bin" direct insert sail c)" = '["zexecute_ins",12,8]'
reject direct key sail c
sed 's/size > 3/size > 4/' sail >wrong
reject direct insert wrong c
sed 's/INT64_C(64)/INT64_C(32)/' c >wrong
reject direct insert sail wrong

cat >leaves <<'JSON'
{"zf":{"conditional":false,"guards":["trace","inside"],"leaf":"pure"},
 "za":{"conditional":true,"guards":[],"leaf":"stub"}}
JSON
expect 51b192956231d98a2246339b703070b6244093d8a55621cfc1320b3ada0add38 cases leaves
printf '%s' '{"zf":{"conditional":false,"guards":["bad!"],"leaf":"pure"}}' >bad
reject cases bad
printf '%s' '[{},{}]' >empty
reject observe empty leaves decoder model
reject report empty decoder leaves model leaves
echo 'decoder_edges checked definition spans, Sail helpers, direct and omitted calls, insert widths and generated reductions'
