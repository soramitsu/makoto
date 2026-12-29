# Synthetic rows with the published per-family target, call and C position
# totals. Family records are reversed and mix flat and nested labels.
def target: "z" + tostring;
def decoder: "d" + tostring;
# Each list is family, start, targets, decoders, calls, C positions.
[[2,0,64,64,176,968], [7,64,281,281,1675,9240], [4,345,43,43,215,1590],
 [5,388,21,21,120,665], [6,409,1,1,5,20], [3,410,4,4,40,200],
 [1,414,68,68,146,675], [0,482,2091,3427,8858,61091]] as $groups |
[range(2573)] as $ids |
[$groups[] | . as [$f,$start,$n,$dec,$calls,$fields] |
    range($calls) as $i |
    (($fields/$calls|floor) + (if $i<($fields%$calls) then 1 else 0 end)) as $w |
    {f:$f, d:(($start+$i%$dec)|decoder), i:($i/$dec|floor),
     k:(($start+($i%$dec)%$n)|target), w:$w,
     s:($w-(if $f==0 and $i<31 then 1 else 0 end))}] as $rows |
[range($rows|length) as $n | $rows[$n] | [$n,.f,[.d,.i,.k]]] as $calls |
[
    ($ids|map({key:target,value:{file:("src/"+(.%11|tostring)+",\"a\".sail"),name:("name"+tostring)}}) | from_entries),
    ($rows | group_by(.d) | map({key:.[0].d,value:{target:.[0].k,calls:
        (sort_by(.i) | map([[range(.s)],[range(.w)],0]))}}) | from_entries),
    ($calls | map(.[2])),
    ($calls | map([((.[0]%7)==1),0])),
    ($ids | map({key:target,value:(.%2)}) | from_entries),
    [[[["?"],["read"],["return"],["fault"]]],[[["write"],["read"]]]],
    ($ids | map(select(.>=64) | {key:target,value:[]}) | from_entries),
    ($calls | map(select(.[1]!=2) | .[0])),
    (range(1;8) as $f |
        ([$groups[] | select(.[0]==$f) | range(.[1];.[1]+.[2]) | target]),
        ($calls | map(select(.[1]==$f) |
            if $f==3 or $f==6 then [.[0],.[2]] else [.[0]]+.[2]+[123] end) | reverse))
]
