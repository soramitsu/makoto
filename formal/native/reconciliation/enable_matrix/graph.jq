# Cover all field widths, type promotion and tied default arms.
def leaves: [
    ["value",false],["value",true],
    ["value",["normal",0]],["value",["undefined",0]],
    ["value",["unsupported",0]],["value",["sme",1]],
    ["value",["sve",3]],["value",["fp",1]],
    ["value",["uncategorized",2]],["value",["notStreaming",1]],
    ["SM",[5,6]],["EL",[10,2,10,2]],["EL",[2,4,5,4]]];
def nodes($fields):
    (leaves +
     [($names[0].flags|keys[]) as $k|[$k,[0,1]]] +
     [["EL3SDDUndefPriority",[0,1]],["EL3SDDUndef",[2,4]]] +
     [($fields|keys[]) as $bank|($fields[$bank]|keys[]) as $key|
      $fields[$bank][$key][1] as $width |
      [$bank+"_"+$key,[range(if $width==6 then 64 elif $width==2 then 4 else 2 end)|2+(.%3)]]])
    as $head | $head+[range($head|length;173) as $i|["FEAT_SVE",[2,$i-1]]];
nodes(.) as $rows |
[[$rows,$rows],{EL3SDDUndefPriority:[0,0],EL3SDDUndef:[1,1],CheckSVEEnabled:[172,172]},.]
