# Thirty-five equally sized decoders exercise both sides of chunk 32.
def name: "zDecoder_\(.+100)";
def program:
    if . < 10495 then . % 4523
    elif . < 10566 then 4523
    elif . < 10865 then 4524
    elif . < 10896 then 4525
    elif . < 11165 then 4526
    elif . < 11205 then 4527
    elif . < 11208 then 4528
    elif . < 11218 then 4529
    elif . < 11228 then 4530
    elif . < 11232 then 4531
    else 4532 end;
def trace:
    if . == 1 or . == 6 or . == 142 or . == 155 then ["reply","first_bitmasks"]
    elif . == 156 then ["reply","second_bitmasks"]
    elif . == 2 then ["if",["reply","fpcr"],["reply","carry"],["reply","fpcr"]]
    elif . == 3 then ["reply","half"]
    else ["num",0] end;
def actions:
    if . == 0 then [[0,1,"e8",["error","Undefined","","where"]],[1,2,"e10",["failed","failed"]],
       [2,3,"e11",["compatible","e5"]],[3,4,"e7",["require","e3","here"]]]
    elif . == 34 then [[0,0,"e32",["helper","DecodeBitMasks",1]]]
    else [] end;
def row:
    if . == 0 then "⟨[⟨e8,.raise (.error \"Undefined\" \"\" \"where\")⟩,⟨e10,.raise (.failed \"failed\")⟩,⟨e11,.compatible e5⟩,⟨e7,.require e3 \"here\"⟩],[⟨0,e5,\"assert\"⟩]⟩"
    elif . == 34 then "⟨[⟨e32,.helper \"DecodeBitMasks\" 1⟩],[]⟩"
    else "⟨[],[]⟩" end;
def chunk($a;$b): "def chunk\($a) : List Code := [\n"+([range($a;$b)|row]|join(",\n"))+"]";
[range(11235) | program] as $ids |
{
    labels: [range(11235)|[(./321|floor|name),.%321,"target"]],
    sites: [$ids[]|[true,.]],
    headers: [range(35)|[name,"ignored",321*.,321,true]],
    calls: [range(35)|[name,$ids[321*.:321*.+321]]],
    events: [range(35)|[name,[true,321,actions,(if .==0 then [[0,"e5","assert"]] else [] end),[]]]],
    source: (chunk(0;32)+"\n"+chunk(32;35)),
    programs: ([range(4523)|[[],["w0"]]]+
        [[[],["s22"]],[[],["h1"]],[[],["h0"]],[["l0"],["w2"]],[[],["w3"]],[[],["s22","w2"]],
         [[],["w1"]],[[],["w6"]],[[],["w142"]],[["l1"],["w156","w156"]]]+
        [range(4533;4817)|[[],["w2"]]]),
    locations: [["a",0,2],["b",1,155]],
    traces: [range(157)|[true,trace]]
}
