# Independent full-size inventories for the five reader entry points.
. as $plan |
def target($n): if $n==68 then $plan.vmrs else "t"+(($n+100)|tostring) end;
def decoder($n): "d"+($n|tostring);
def arity($n): if $n<9 or ($n>=10 and $n<42) then 5 else 4 end;
def params($n): [range(arity($n)) | ["x"+tostring]];
def args($n): [range(arity($n))];
def decl($name): "function "+$name+" x = {\n    "+(($plan.sail[$name]//["x"])|join("\n    "))+"\n}";
def loop($n):
  ["PSTATE.N "+(if $n<29 then "AddWithCarry(x)" elif $n<35 then "x * y" else "x" end),
   "zPSTATE.zN = UINT64_C(32) , true; "+
    (if $n<28 then "zALUExceptionReturn( if (have_exception) zALUWritePC(" else "" end)+
    (if $n<56 then "zR_set(" else "" end)+
    (if $n<29 then "zAddWithCarry( >> INT64_C(3)" elif $n<35 then "mult_int(" else "" end)];
def reply($name):
    if $name=="ALUExceptionReturn" then ($plan.compiled|join("\n"))
    elif $name=="BXWritePC" then "if (b) { x = false; } else { x = false;"
    elif $plan.replies[$name] then
      (if $name=="ConstrainUnpredictable" then "zwhich " else "" end)
      +"zcbz312 = "+$plan.replies[$name]+";\nreturn zcbz312;"
    else "x" end;
{
  select: [
    ([range(2573) as $n|{key:target($n),value:{
      file:(if $n<471 then $plan.file else "other" end),parameters:params($n)}}]|from_entries),
    ([range(471) as $n|{key:target($n),value:
      ([$plan.file,"("+(params($n)|map(.[0])|join(", "))+")"]+
       (if $n<69 then loop($n) else ["",""] end))}]|from_entries),
    [range(64)|"u"+tostring]
  ],
  bind: [
    [range(68) as $n|{target:target($n),parameters:params($n)}],
    [range(3909) as $i|[decoder($i),target($i%68),$i,1,true,null]],
    [range(11235) as $i|[decoder($i),0,(if $i<146 then target($i%68) else "other" end)]],
    [range(11235)|[true,.%57]],
    {calls:([range(146)|{key:decoder(.),value:[.]}]|from_entries),rows:[range(146)|args(.%68)]},
    ([range(146) as $i|{key:decoder($i),value:{
      target:target($i%68),calls:[[args($i%68),args($i%68),args($i%68)]]}}]|from_entries)
  ],
  boundary: ([$plan.boundary+$plan.unknown | .[]|{key:.,value:reply(.)}]|from_entries),
  text: (($plan.premises+[$plan.boundary[]|decl(.)])|join("\n")),
  controls: [[range(68)|loop(.)],
      [{AddWithCarry:"UInt(carry_in)"},
       {AddWithCarry:"sail_signed(",ASR_C:"arith_shiftr(",LSR_C:"shiftr(",RRX_C:"zBit(zcarry_in)"}]]
}
