# Cover all three families with and without a decoder gate. Include two
# identical local reads and reverse their order in the parent inventory.
def coord($p):
  if $p < 1078 then ["d0",$p,0] else ["d1",$p-1078,0] end;
def helper($p):
  if $p < 17 or ($p >= 1078 and $p < 1095) then ["carry"]
  elif $p < 462 or ($p >= 1095 and $p < 1200) then ["table"]
  else [] end;
([range(811),range(1078;1201)]) as $writes |
([range(46) | ["d0","x",("z"+(.%45|tostring))]]) as $reads |
{calls:{d0:[range(1078)],d1:[range(1078;1201)]},
 programs:[range(1201) as $p |
   [[],[("w"+($p|tostring)),(if ([0,70,443,1078,1098]|index($p)) != null
        then "s109" else "b0" end)]]],
 gates:{d0:true},
 forms:([range(109)]+[["simd_imm",1]]),
 sites:{d0:{},d1:{}},
 uses:{bindings:[range(811)|coord(.)],locals:($reads|reverse)},
 bindings:[$writes[] as $p | coord($p)+["x","z",$p,
   (helper($p)+(if $p < 811 then ["ConditionPassed"] else [] end)),[]]],
 locals:([$reads[]+[0,1,["ConditionPassed"]]]+[["d1","q","v",1,0,[]]]),
 carry:[$writes[]|select(helper(.)==["carry"])|coord(.)],
 replies:[$writes[]|select(helper(.)==["table"])|coord(.)]}
