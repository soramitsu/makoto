# Two or three unproved operands per call, in the original family counts.
def name($k): "d"+("0000"+($k|tostring))[-4:];
def attributes($i):
  (if $i < 2666 then "id" elif $i < 5476 then "writes"
   elif $i < 5578 then "undefined" else "reg_shift" end) as $op |
  ["x"+($i|tostring), [$op,$i], ["tree",$i]];
def slot($j): "z"+($j|tostring);
def cols($k): if $k < 46 then 3 else 2 end;
def ofs($k): 2*$k+([$k,46]|min);
def anon($k;$j): ($j == 0 or ($k < 75 and $j == 1));
def decoder($k):
  if $k < 2901 then [range(cols($k))] as $js |
    {shapes:[cols($k)-2],calls:[[[$js[]|attributes(ofs($k)+.)[0]],
      [$js[]|slot(.)],[$js[]|if anon($k;.) then "anonymous"
                             elif .==1 then "name" else "shadow" end]]]}
  elif $k < 2940 then {shapes:[2,2,2,2,2],calls:[range(5)|
    [["x","dimension"],["zx","zt"],["name","dimension_temp"]]]}
  else {shapes:[3],calls:[[[],["UNIT"],["unit"]]]} end;
[range(2941)|decoder(.)] as $decoders |
{reports:["model","sig","base",{model:"model"},{model:"model",signatures:"sig"},
          {model:"model",signatures:"sig",operands:"base"}],
 sites:([range(2941)|{key:name(.),value:{calls:$decoders[.].calls}}]|from_entries),
 shapes:{rows:[[["other"],["other"]],[["other"],["other"],["other"]],
               [["field",7],["other"]],[["unit"]]],
         calls:([range(2941)|{key:name(.),value:$decoders[.].shapes}]|from_entries)},
 named:([range(2901) as $k |{key:name($k),value:([range(cols($k))|
       select(anon($k;.)|not)|{key:slot(.),value:attributes(ofs($k)+.)}]|from_entries)}]|from_entries),
 anonymous:([range(2901) as $k|{key:name($k),value:[range(cols($k))|
       select(anon($k;.))|attributes(ofs($k)+.) as $t|
       {call:0,slot:slot(.),source:$t[0],source_tree:$t[1],c_tree:$t[2]}]}]|from_entries),
 dimensions:([range(2901;2940)|{key:name(.),value:{parent_shapes:[2,2,2,2,2]}}]|from_entries)}
