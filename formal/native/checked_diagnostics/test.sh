#!/bin/sh
# Portable, non-executing controls. The Darwin run measures real instruction
# bytes, rebuilds the candidate and invokes the kernel and dynamic loader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/checked-diagnostics.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/checked_diagnostics
else
    tool=$(realpath "$1")
fi
cd "$tmp"
reject() {
    if "$tool" "$@" >output 2>error || [ -s output ]; then
        echo "unexpected result for $*" >&2
        exit 1
    fi
    grep -q 'invalid checked image' error
}
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
mkdir checked faults calls
echo '{"proof_directory":"proofs-ok","v":1}' >receipt
[ "$("$tool" directory receipt)" = proofs-ok ]
"$tool" strip receipt >plain
[ "$("$tool" directory plain)" = . ]
reject same receipt plain
for bad in '..' 'proofs-../..' 'proofs-a\\b' 'proofs-x\n'; do
    printf '{"proof_directory":"%s"}' "$bad" >bad
    reject directory bad
done
echo '{"n":1,"n":2}' >bad
reject canonical bad

# The decoder consumes ten words. One MOV per window, status 104.
jq -nr 'range(103) | ("00"*32)+"000d8052"+"00000000"' | xxd -r -p >after.dylib
echo '{"text":0,"sections":[["","",0,4120,0]]}' >layout
jq -nr '"import Diagnostics", (range(103)*40 | "theorem block\(.) : decode \(.) [0, 0, 0, 0, 0, 0, 0, 0, 1384123648, 0] = some ⟨1, 2, 3, 4, 104⟩ := by decide +kernel")' >Candidate.lean
cp Candidate.lean faults/Example.lean
printf old >before.dylib
before=$(sha before.dylib)
after=$(sha after.dylib)
proof=$(sha Candidate.lean)
jq -n --arg image "$after" --arg proof "$proof" '{
    image_sha256:$image,core:"c",source_certificate:"s",generated_proof_sha256:$proof,
    guard_rule_sha256:{"Example.lean":$proof},write_exit_pairs:103,distinct_faults:83,
    source_sites_with_guard_correspondence:83,diagnostics_without_guard_correspondence:[],
    guard_correspondence_scope:{from_entry_or_entry_prefix:103,at_other_typed_operand_states_only:0,at_UTF_loop_head:0},
    blocks:[range(103)|{address:(.*40),site:("s"+(.%83|tostring)),status:104}]
}' >current
jq --arg image "$before" '.image_sha256=$image|.proof_directory="proofs-test"' current >reference
jq -n --arg image "$before" '{image_sha256:$image,canonical_core:"c",source_certificate:"s",
    generated_c_sha256:"g",entries:2,functions:2,emitter_source_obligations:{count:3}}' >baseline
jq --arg image "$after" '.image_sha256=$image' baseline >candidate
echo '{"core":"c","ofuda":"s"}' >binding
jq '{image_sha256}' current >checked/loader.json
jq -n --arg proof "$proof" '{Example:{source_sha256:$proof},Candidate:{source_sha256:$proof}}' >modules
cp modules old-modules
pin=$(sha reference)
"$tool" bind "$pin"
reject bind "$after"
for key in image_sha256 source_certificate canonical_core generated_c_sha256 functions entries emitter_source_obligations; do
    jq --arg k "$key" '.[$k]=null' candidate >change
    mv candidate clean
    mv change candidate
    reject bind "$pin"
    mv clean candidate
done
"$tool" correspondence faults .
echo '{}' >old-modules
reject correspondence faults .
cp modules old-modules
echo changed >>faults/Example.lean
reject correspondence faults .
cp Candidate.lean faults/Example.lean
for change in '.distinct_faults=82' '.diagnostics_without_guard_correspondence=[0]' '.guard_correspondence_scope.from_entry_or_entry_prefix=102'; do
    cp current keep
    cp reference saved
    jq "$change" keep >current
    jq "$change" saved >reference
    reject correspondence faults .
    mv keep current
    mv saved reference
done
"$tool" statuses after.dylib layout current Candidate.lean CheckedStatus.lean >results
jq -e 'length==103 and (map(.changed_image_sha256)|unique|length)==103 and all(.changed_status==105)' results >/dev/null
[ "$(grep -c '^theorem ' CheckedStatus.lean)" = 309 ]
jq '.blocks[4]=.blocks[0]' current >bad
reject statuses after.dylib layout bad Candidate.lean unexpected
jq '.blocks[0].status=101' current >bad
reject statuses after.dylib layout bad Candidate.lean unexpected
printf x >>Candidate.lean
reject statuses after.dylib layout current Candidate.lean unexpected
[ ! -e unexpected ]

# Exercise the two widths and all three physical outcomes per width.
jq -n '
    def op($n;$op;$left;$right): {site:($n-2),kind:{Let:{dst:$n,rv:{Binary:{lhs:$left,op:$op,rhs:$right}}}}};
    def rotate($name;$width):
        ("U"+$width) as $ty |
        {name:{module:$name,name:"rotate_right"},ret:{Int:$ty},
        params:[{local:0,mode:"Value"},{local:1,mode:"Value"}],
        locals:([$ty,"U32",$ty,"U32",$ty,$ty]|map({ty:{Int:.}})),
        body:[op(2;"Shr";{Copy:0};{Copy:1}),
              op(3;"Sub";{Const:{Int:{ty:"U32",value:$width}}};{Copy:1}),
              op(4;"ShlWrap";{Copy:0};{Copy:3}),
              op(5;"BitOr";{Copy:2};{Copy:4}),{site:4,kind:{Return:{value:{Copy:5}}}}]};
    {fns:[rotate("sha2";"32"),rotate("sha512";"64")]}
' >core
jq -n '{fault_selection_all_u32_counts:["sha2::rotate_right","sha512::rotate_right"],
    blocks:[("sha2","sha512") as $m|(0,2) as $n|{site:"\($m)::rotate_right#s\($n).shift.1",status:104,message:"fault"}]}' >report
"$tool" calls core report calls >plan
printf '0 0 32 1 2\n1 0 32 32 2\n2 0 32 0 2\n3 1 64 1 2\n4 1 64 64 2\n5 1 64 0 2\n' >expected
cmp plan expected
for i in 0 1 2 3 4 5; do
    : >"calls/$i.out"
    : >"calls/$i.err"
    case $i in
        0|3) printf 0 >"calls/$i.status" ;;
        *) printf 104 >"calls/$i.status"; echo fault >"calls/$i.err" ;;
    esac
done
echo 3221225472 >calls/0.out
echo 13835058055282163712 >calls/3.out
"$tool" observed core report calls >physical
jq -e 'map(.status)==[0,104,104,0,104,104] and map(.count)==[1,32,0,1,64,0]' physical >/dev/null
for observation in calls/*.*; do
    cp "$observation" good
    printf x >>"$observation"
    reject observed core report calls
    mv good "$observation"
done
jq '.fns[1].body[1].kind.Let.rv.Binary.op="SubWrap"' core >bad
reject calls bad report calls
echo 'Checked archive and build identity, 103 status edits, six call outcomes and rejection controls.'
