# Synthetic input with the production cardinalities and four exclusions.
def key($i):
   if $i<90 then "zexecute_aarch32_instrs_A"
   elif $i<129 then "zexecute_aarch64_instrs_integer_B"
   elif $i==129 then "zexecute_aarch64_instrs_integer_pac"
   elif $i==130 then "zexecute_aarch64_instrs_integer_crc"
   elif $i==131 then "zexecute_aarch64_instrs_integer_tags"
   else "other_" end + (($i+1000)|tostring);
def calls($i):
   if $i<88 then ["zR_set","zR_read"]
   elif $i==88 then ["zR_read"]
   elif $i==89 then ["zR_set","zOther"]
   else ["zX_set"] end;
def selected: range(129) | select(.<88 or .>=90);
def row($i):
   [(if $i<2090 then "projection only" else "prior" end),key($i),
    (if $i<12 then "3" else "2" end),(if $i<40 then "8" else "9" end),"a,\"b\""];
def term($i): [calls($i)[] | ["call",0,.,[]]];
{
  csv: ([["family_packet","generated_c_function","call_sites","c_positions","example"]]
       +[range(2090;-1;-1)|row(.)]),
  calls: ([range(90) as $i|{key:key($i),value:calls($i)}]|from_entries),
  static: ([selected as $i|{key:key($i),value:calls($i)}]|from_entries),
  dynamic: ([selected as $i|{key:key($i),value:{steps:$i,more:1}}]|from_entries),
  bodies: ([selected as $i|{key:key($i),value:[[],"source","C",term($i),term($i),term($i)]}]|from_entries),
  edits: [{SignedSatQ:"if i > pow2",X_set:"n != 31"},{zRmode_set:"zgsz35147 = false",zread_gpr:"x = zR13; y = zR13;"}],
  helpers: [{saturate:[]},{saturate:[]},[0],[0],[1],{g:"source"},{g:"C"},{h:"body"},{h:"fragment"},{k:"register"}]
}
