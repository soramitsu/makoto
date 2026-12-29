# Reproduce the complete position and call counts. The 711 affected
# targets have four or five calls each. Another 39 supply dimensions.
def decoder($k): "d"+($k|tostring);
def address($k;$i): 4*$k+([$k,57]|min)+$i;
def order:
  [range(711) as $k |range(if $k < 57 then 5 else 4 end) as $i |
    address($k;$i) as $p |
    range(if $p < 46 then 3 else 2 end) as $j |
    ([decoder($k),$i,$j,"x","y","name"]) +
    (if $j==0 and $p < 2810 then [["writes"],[],"writes"]
     elif $j==1 and $p < 2666 then [["id"],[],"scalar"]
     elif $p < 2722 then [["undefined"],[],"helpers"]
     else [["reg_shift"],[],"helpers"] end)];
def shapes($k):
  if $k < 711 then [range(if $k < 57 then 5 else 4 end) as $i |
    address($k;$i) | if . < 46 then 0 elif . < 996 then 1 else 2 end]
  elif $k < 750 then [3,3,3,3,3]
  elif $k < 2571 then [4,5,6]
  else [7,8] end;
def slots($k):
  (if $k < 2 then 7 else 6 end) as $fixed |
  [range($fixed)|["field",(($k+.)%311)]] as $base |
  if $k < 3 then [range(if $k==0 then 3 else 2 end)|["other"]]+$base
  elif $k==3 then [$base[0],["other"]]+$base[1:]
  else $base end;
.reads as $reads |
order as $rows |
[$rows[]|select(.[8]=="scalar")|.[:3]] as $scalar |
[$rows[]|select(.[8]=="writes")|.[:3]] as $write |
[$rows[]|select(.[8]=="helpers")|.[:3]] as $helpers |
[$rows[]|select(.[6][0]=="undefined")|.[:3]] as $choice |
[$rows[]|select(.[6][0]=="reg_shift")|.[:3]] as $fixed |
[$scalar[]|((.[0][1:]|tonumber)) as $k |
    .+[if .[1]==0 and $k < 576 then $k else 576 end]] as $instances |
{rules:[$rows,$scalar,$write,$helpers,$choice,$fixed,[range(372)|"rule"+(.%26|tostring)],
       [$write[]|.+["x","y",.[1],[],[]]],
       [$instances,$reads[1]+[[["lit",0],"bits(64)","uint64_t"]],$reads[2],$reads[3],$reads[4]]],
 primary:[range(4651)|slots(.)],
 calls:([range(3909)|{key:decoder(.),value:shapes(.)}]|from_entries),
 dimensions:([range(711;750)|{key:decoder(.),value:{size:16,arms:
              [range(5)|[.,if .%2==1 then 5 else null end]]}}]|from_entries),
 sites:([range(3909)|{key:decoder(.),value:{target:("t"+(.%2573|tostring))}}]|from_entries)}
