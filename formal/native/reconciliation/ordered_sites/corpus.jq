# Generated records with the full call population. Four programs are
# shared by both gate classes. One write goes through a local binding.
def decoder($d): "d" + (("0000" + ($d|tostring))[-4:]);
def width($p): if $p >= 409 and $p < 1856 then 6 else 7 end;
def program($i):
  if $i < 404 then $i + 4 elif $i < 428 then 408
  elif $i < 1078 then $i%4 else (($i-1078)%4412) as $p |
    if $p < 4408 then $p+409 else $p-4408 end end;
def ordinal($i):
  if $i < 70 then $i elif $i < 9095 then $i+1008
  elif $i < 10103 then $i-9025 else $i end;
def parts:
  [range(3909) as $d |
    (if $d < 14 then 5 elif $d < 264 then 6 elif $d < 1769 then 5 else 1 end) as $n |
    (if $d < 14 then $d*5 elif $d < 264 then 70+($d-14)*6
     elif $d < 1769 then 250+$d*5 else 9095+$d-1769 end) as $k |
    {name:decoder($d),target:("t"+($d%2573|tostring)),offset:$k,count:$n,
     gated:(ordinal($k)<1078),inventory_index:$d,
     programs:[range($k;$k+$n)|ordinal(.)|program(.)]}];
def args($n): [range($n)];
parts as $parts |
{programs:[range(4817) as $p |
  [(if $p==4 then ["l0"] else [] end),[(if $p>4 and $p<408 then "w1"
      elif $p==408 then "s22" else "b0" end)] + [range(width($p)-1)|"b1"]]],
 locations:[[1,0]],traces:[[true,1],[true,2]],
 forms:([range(22)]+[["flag","in_it"]]),
 calls:([$parts[]|{key:.name,value:.programs}]|from_entries),
 gates:([$parts[]|select(.gated)|{key:.name,value:true}]|from_entries),
 sites:([$parts[] as $p | {key:$p.name,value:{target:$p.target,calls:
   [range($p.count) as $i | width($p.programs[$i]) as $w |
     [args($w),args($w+(if $p.offset+$i < 31 then 1 else 0 end))]]}}]|from_entries),
 parts:$parts}
