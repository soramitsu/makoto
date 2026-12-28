# Reconstruct the two parent inventories independently of the checker.
def rows: .parts[] as $p | range($p.count) as $i | [$p,$i];
def guards($i): [["VL",64,false],["VL",128,true],["esize",$i,true]];
[.sites,
 [rows | [.[0].name,.[1],.[0].target]],
 [rows | [.[0].gated,.[0].programs[.[1]]]],
 ([.parts[]|select(.count>1) | {key:.name,value:(
     {target,offset,count,gated,inventory_index,program:(.inventory_index%9),
      source_calls:[range(.count)| .+10],c_calls:[range(.count)| .+20],
      guards:[range(.count)|guards(.)]})}]|from_entries),
 [rows|select(.[0].count>1)|.[0] as $p|.[1] as $i|
    [$p.name,$i,$p.offset+$i,$i+10,$i+20,[["VL",128],["esize",$i]]]],
 [rows|select(.[0].count>1)|[.[0].name,.[1]]]]
