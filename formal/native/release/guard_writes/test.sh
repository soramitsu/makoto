#!/bin/sh
# The small observation tests the renderer independently of Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/guard_writes
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
# One STR X0,[X8] and one STUR Q0,[X8,#8]. Only the final failure
# instruction is absent from the union of the supplied normal paths.
jq -n '
    def row($name; $base; $size; $paths):
        {name:$name,start:$base,size:32,depths:[range(8)|64],
         site:{frameDepth:16,fp_offset:-8,save:$base,checkAt:($base+20),failure:($base+28)},
         samples:[$paths[] | [[range($size)],[range($size)],.]]};
    [row("sha2";64;8;[[range(7)]]), row("sha512";96;24;[[0,1,2,3,4],[1,5,6]])]
' >inputs
printf '%032d000100f9%056d0081803c%024d\n' 0 0 0 >body.hex
xxd -r -p body.hex >code
render() {
    "$bin" "$1" "$2" "$here/../guard_indirect_final.lean.inc" "$here/../guard_indirect_init.lean.inc" \
        "$here/Constructor.lean.inc" "$here/Mutation.lean.inc" "$here/Report.json.in" "$here/Mutation.json.in"
}
reject() {
    rc=0
    render "$@" >bad 2>error || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid guarded constructor observations' error
}
render inputs code >packet
jq -e '
    (.[0] | contains("theorem preserved_sha2 ") and contains("theorem mutated_overlaps ")) and
    (.[1][0].writes == [{region:"result",offset:0,pc:80,size:8}]) and
    (.[1][1] | .tags==2 and .guard == -24 and .hidden_result_size==24 and
        .writes==[{region:"result",offset:8,pc:112,size:16}] and
        .mutation.pc==112 and .mutation.replacement==1017054112)
' packet >/dev/null
for edit in '.[0].depths[4]=32' '.[1].samples[0][0][1]=3' '.[1].samples[1][2]=[6]' \
    '.[0].samples[0][2]+=[7]' '.[0].site.save+=1' '.[1].site.fp_offset="-8"' \
    '.[0].samples=[]' '.[1].size=28' '.[0].name="sha512"' 'del(.[1])'
do
    jq "$edit" inputs >changed
    reject changed code
done
for change in 's/000100f9/200000f9/' 's/0081803c/00000000/'; do
    sed "$change" body.hex | xxd -r -p >changed
    reject inputs changed
done
echo 'Checked two guarded constructor proposals and 12 refusals.'

# A short caller with four stores through X19, a masked byte store and a
# compressor call. The synthetic frame puts the guard 72 bytes below SP.
updates() {
    "$bin" updates "$1" "$2" "$here/Guarded.lean.inc" "$here/Overlap.lean.inc" \
        "$here/Indexed.lean.inc" "$here/Wider.lean.inc" "$here/Context.lean.inc" \
        "$here/Inventory.lean.inc" "$here/Site.json.in" "$here/Update.json.in" "$here/Overlap.json.in"
}
reject_update() {
    rc=0
    updates "$@" >bad 2>error || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid guarded call observations' error
}
cat >call <<'JSON'
{"site":{"start":2048,"save":2048,"frameDepth":16,"fp_offset":-56,"checkAt":2112,"reversed_loads":false},
 "rows":[{"caller":"sha2::update","callee":"sha2::compress","pc":2096,"target":1576,"caller_stack_bytes":176,
          "state_offset_from_entry_sp":-176,"state_bytes":32,"block_offset_from_entry_sp":-144,"block_bytes":64}]}
JSON
cat >caller.hex <<'HEX'
1f2003d51f2003d51f2003d51f2003d5
f7830091f30300aa09154092aa164038
ea6a2938600200ade0030091e1830091
7effff976002823c600200f9600a00f9
1f2003d5
HEX
xxd -r -p caller.hex >caller
updates call caller >packet
jq -e ' (.[0] | contains("theorem guarded2096 ") and contains("theorem indexedGuard ")
               and contains("theorem overlapping_mutable_state") and contains("[2080, 2084, 2100, 2104, 2108]"))
    and .[1][0].guard_offset_from_entry_sp == -72
    and .[2].cursor_store_pc == 2080 and .[2].context_register_setup_pc == 2068
    and ([.[2].context_stores[].size] == [32,16,8,8]) and .[2].overlap_control.cursor==72
    and .[3].pc==2088 and .[3].state_from_entry_sp == -72' packet >/dev/null

jq '.rows[0].caller="sha2::digest"' call >plain
updates plain caller >packet
jq -e '.[2]==null and .[3]==null and (.[0]|contains("theorem guarded2096 "))' packet >/dev/null
for edit in '.site.checkAt=2096' '.site.save=2084' '.rows+=.rows' '.rows[0].state_bytes=64' \
            '.rows[0].caller="sha512::update_prefix"'; do
    jq "$edit" call >changed
    reject_update changed caller
done
for edit in 's/f7830091/1f2003d5/' 's/f30300aa/1f2003d5/' 's/09154092/09194092/' \
            's/aa164038/ca164038/' 's/ea6a2938/1f2003d5/' 's/600200ad/1f2003d5/'; do
    sed "$edit" caller.hex | xxd -r -p >changed
    reject_update call changed
done
echo 'Checked guarded calls, four context stores, two overlap proofs and 11 refusals.'
