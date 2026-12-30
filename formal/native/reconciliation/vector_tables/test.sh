#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/vector_tables
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid vector table' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# The three digests come from the original independent Python emitters.
jq -cn '[range(4817) | [[],[range(if . < 170 then 6 elif . < 340 then 5
    elif . == 340 then 8 elif . == 341 then 7 elif . == 4815 then 15 else 0 end)]]]' > programs
jq -cn '[range(281) | {target:("T"+tostring),parameters:[0,1,2,3,4],
    source:[1,2,true,false,["add",["arg",1],["lane"]]],
    emitted:[2,1,false,true,["pair",["previous"],["add",["arg",1],["lane"]],.]]}]' > vector.rows
jq -cn '[range(1675) | [(. * 8 % 11235),("D"+(.%281|tostring)),(. / 281|floor),
    ("T"+(.%281|tostring)),(.%170 + if . < 865 then 0 else 170 end)]]' > vector.calls
for family in predicate remaining; do
    case $family in
        predicate) count=43; sites=215; split=85; a=340; b=341; name=pAnd ;;
        remaining) count=21; sites=120; split=65; a=0; b=170; name=rotate ;;
    esac
    jq -cn --arg name "$name" --argjson n "$count" '[range($n) |
        {target:("T"+tostring),parameters:[0,1,2,3,4],source:$name,emitted:$name}]' > "$family.rows"
    jq -cn --argjson k "$sites" --argjson n "$count" --argjson split "$split" \
        --argjson a "$a" --argjson b "$b" '[range($k) | [(11234-.),("D"+(.%$n|tostring)),
        (. / $n|floor),("T"+(.%$n|tostring)),(if . < $split then $a else $b end)]]' > "$family.calls"
done
for mode in vector predicate remaining; do
    rows=$mode.rows
    calls=$mode.calls
    base=$here/Rows.lean.in
    "$bin" "$mode" "$rows" "$calls" programs "$base" > actual
    case $mode in
        vector) matches actual 7a38b3a42fd9c638b353a98ed311978e416b1a73b45228316c5085b2b6326271 ;;
        predicate) matches actual d72ea3580dd827c5ef89cd74e557fbabe828bf80aaf1634ee041bd0acfccf2e8 ;;
        remaining) matches actual 6280eeb4cc5cbbd5fd3d092fa93668c3751ffe10f5f1aff4a8398be2e79385ba ;;
    esac
    for edit in '.+[.[0]]' '.[0][3]="missing"' '.[0][4]=4817' '.[0][0]=11235'; do
        jq -c "$edit" "$calls" > bad
        reject "$mode" "$rows" bad programs "$base"
    done
done
jq -c '.[0].source[4]=["add",1,2,3,4]' vector.rows > bad
reject vector bad vector.calls programs "$base"
for edit in 'del(.[0])' '.[0][1]=[range(16)]'; do
    jq -c "$edit" programs > bad
    reject vector vector.rows vector.calls bad "$base"
done
reject vector vector.rows vector.calls programs missing
echo '[2,3]' > counts
trap_record() {
    printf '\001\000\000\000\000\000\000\000\000\000\000\146'
    dd if=/dev/zero bs=324 count=1 2>/dev/null
}
dd if=/dev/zero bs=40 count=5120 > search.expected 2>/dev/null
{ trap_record; trap_record; cat search.expected; } > search
test "$("$bin" verify-search search.expected search)" = '[336,672,703,704,205471]'
for offset in 336 672 703 704 205471; do
    cp search changed
    printf '\003' | dd of=changed bs=1 seek=$offset conv=notrunc 2>/dev/null
    reject verify-search search.expected changed
done
head -c 205471 search > changed
reject verify-search search.expected changed
echo 'Checked PNEXT access, every packed destination and flags, five changed bytes and truncation.'
{ trap_record; trap_record; trap_record; } > denied
for mode in verify-predicate verify-remaining; do
    width=40
    if [ "$mode" = verify-remaining ]; then width=256; fi
    dd if=/dev/zero bs=$width count=3 > expected 2>/dev/null
    test "$("$bin" "$mode" counts expected expected denied)" = ok
    head -c $((3*width-1)) expected > bad
    reject "$mode" counts expected bad denied
    printf '\001' >> bad
    reject "$mode" counts expected bad denied
    head -c 1007 denied > bad
    reject "$mode" counts expected expected bad
    for offset in 0 11 1007; do
        cp denied bad
        printf '\003' | dd of=bad bs=1 seek=$offset conv=notrunc 2>/dev/null
        reject "$mode" counts expected expected bad
    done
done
printf '%s\n' '[["zA",8,[],0],["zB",16,[],2],["zA",8,[],1]]' > labels
test "$("$bin" verify-vector labels expected expected denied)" = \
    '{"controls":["low","upper","last","omitted","trap"],"targets":2,"widths":{"8":2,"16":1}}'
reject verify-vector labels expected expected bad
head -c 512 expected > bad
reject verify-vector labels expected bad denied
for offset in 0 255 767; do
    cp expected bad
    printf '\003' | dd of=bad bs=1 seek=$offset conv=notrunc 2>/dev/null
    reject verify-vector labels expected bad denied
done
echo "Matched three Lean tables, both observation layouts and five vector controls"
# Synthetic operands retain the pinned populations and field totals.
for family in predicate remaining; do
    jq -cn --arg family "$family" '
      ($family=="predicate") as $pred |
      [range(if $pred then 43 else 21 end) as $d |
        (if $pred then (if $d<17 then 8 else 7 end) elif $d<13 then 6 else 5 end) as $w |
        {decoder:("decoder"+($d|tostring)),
         target:(if $d==0 then (if $pred then "zexecute_CMP0" else "zexecute_PMOV_Z_PI_B" end)
                 else "t"+($d|tostring) end),
         parameters:[range($w)], source:(if $pred then "pAnd" elif $d==1 then "duplicateQ" else "rotate" end),
         n:(if $pred or $d<13 then 5 elif $d==20 then 6 else 7 end)}] as $r |
      [$r[] as $x | range($x.n) | [$x.decoder,.,$x.target]] as $l |
      {rows:$r, labels:$l, sites:[range($l|length) | [false,.]],
       positions:{calls:(reduce range($l|length) as $i ({}; .[$l[$i][0]] += [$i])),
        rows:[$r[] as $x | range($x.n) as $i | [$x.parameters[] |
          if .==0 then ["integer_literal", [128,256,512,1024,2048][$i%5]]
          elif .==3 then ["local_literal",0] elif .==6 then ["enumVal","SVECmp",4] else null end]],
        complete:[range($l|length)|($pred or .<95)]},
       programs:[$r[] as $x | range($x.n) | [(if $x.source=="duplicateQ" then [] else ["p1"] end),
            [$x.parameters[] | (["x","x","w7","w8","s21"][.] // "x")]] ]}' > "$family.fixture"
    for key in rows labels sites positions programs; do
        jq -c ".$key" "$family.fixture" > "$family.$key"
    done
done
for family in predicate remaining; do
    mode=select-$family
    "$bin" "$mode" "$family.rows" "$family.labels" "$family.sites" "$family.positions" "$family.programs" > actual
    case $family in
        predicate)
            matches actual ab345b912ccdf3b6a3a4e72a0abf37bc74e214c49dc651362cdffe5f5831e5c4
            set -- '.positions.rows[0][6][2]=6' '.positions.rows[0][0][1]=256' ;;
        remaining)
            matches actual 4633246aa615b118689d24958ace83298c772fac09f5ad82f468a65cd3b9fac0
            set -- '.programs[5][1][2]="x"' '.programs[0][0]=[]' '.positions.rows[0][3][1]=1' ;;
    esac
    for edit in "$@" '.sites[0][0]=true' '.positions.rows[0][0][1]=123' '.rows[0].parameters=[]' \
                '.positions.complete[0]=false' '.programs[0][1]=[]' '.labels|=.[1:]'; do
        jq -c "$edit" "$family.fixture" > bad
        for key in rows labels sites positions programs; do jq -c ".$key" bad > "$key"; done
        reject "$mode" rows labels sites positions programs
    done
done
echo "Matched 215 predicate calls and 120 deferred calls"
cat > predicate.bodies <<'JSON'
[["P_set(d, PL) P_set(d, PL)","if (have_exception) zPSTATE.zN = zCmp_EQ != x = eq_int( if (have_exception)",true,false],
 ["ActivePredicateElement(mask, e, P_set(d, PL)","if (have_exception)",false,true]]
JSON
cat > remaining.bodies <<'JSON'
[["Z_set( by 1 in inc Z_set(","if (have_exception) > x > sail_assert( sail_assert( div_real( update_lbits( zSP_read == INT64_C(31)",false,false]]
JSON
cat > extend.rows <<'JSON'
[{"target":"zexecute_A","source":"extend","domain":{"s_esize":[16]}},
 {"target":"zexecute_B","source":"extend","domain":{"s_esize":[32]}}]
JSON
cat > extend.sail <<'SAIL'
function decode_A x = if (match size { [bitzero, _] => true, _ => false }) : bool
 then { throw(Error_Undefined()) }; let 'esize = (8 << UInt(size)); let 's_esize = 16; match VL
function decode_B x = if size != 0b11 then { throw(Error_Undefined()) };
 let 'esize = (8 << UInt(size)); let 's_esize = 32; match VL
SAIL
"$bin" changes-predicate predicate.bodies > actual
matches actual 731168617144f2ed9c7fd3b5d68e857c7c3d7873b3d5d040d4321f71e5c13263
"$bin" changes-remaining remaining.bodies > actual
matches actual f6463d129b687d435d8352be5f91cb24199c0af46624097e4e589ca7c21b88e5
for family in predicate remaining; do
    sed 's/have_exception/already_changed/g' "$family.bodies" > bad
    reject "changes-$family" bad
done
test "$("$bin" extension-guards extend.rows extend.sail)" = ok
for edit in 's/bitzero/bitone/' 's/!=/==/' 's/ = 32/ = 16/'; do
    sed "$edit" extend.sail > bad
    reject extension-guards extend.rows bad
done
echo "Matched 16 source edits and checked both extension guards"
