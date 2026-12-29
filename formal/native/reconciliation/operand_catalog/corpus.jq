# Repeated selectors test use multiplicity. The first 68 locals are read
# before the final write, with a shorter active prefix.
def decoder: "d"+tostring;
def variable: if .<68 then "wback" else "scale" end;
def prefix: if .<68 then 1 else 2 end;
def path: if .<68 then ["tagchecked"] else ["end","scale"] end;
def pick: ["pick",variable,["lit",3],["lit",7]];
def expr: ["add",pick,["sub",pick,if .<2 then pick else ["lit",0] end]];
def reads: [
  [range(576)|[decoder,0,1,.]],
  [range(576)|[expr,"bits(64)","uint64_t"]],
  [range(576)|[decoder,variable,"z",2]],
  [range(576)|[decoder,variable,"z",prefix,2,14,
     ([[0,1,11,path],[0,1,13,path]]+if .<2 then [[0,1,10,path]] else [] end)]],
  [range(576)|[decoder,variable,"z",(.%4),prefix,
    (if .%3==0 then ["ConditionPassed"] else [] end)]]];
def primary: [range(4651)|[["field",(.%311)],["other"]]];
def render: [
  [[16,5,null],[32,4,128]],
  [range(4817)|[["p0","p1"],["b0","h5","s11","w3","d0","d1",("b"+(.%311|tostring))]]],
  [["wback",1,0],["scale",2,1]]];
{reads:reads,primary:primary,render:render}
