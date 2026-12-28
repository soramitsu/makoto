def name($i):
    if $i==0 then "zdecode_AND_Z_ZI__" elif $i==1 then "zdecode_DUPM_Z_I__"
    else "decoder_\($i)" end;
def mode($i): if $i<4 then "sliced" elif $i<8 then "logical" else "bitfield" end;
def prior($i): if $i<4 then 0 elif $i<8 then 1 else 3 end;
def calls($i): if $i<4 then 5 else 1 end;
def tests($i): [range(prior($i))|[2,3,("e"+(.|tostring)),["error","Undefined","","test.sail:1.2"]]];
def positions($i):
    if $i==1 then [[3,6]] elif $i<4 then [[2,1]]
    elif $i<8 then [[2,142]] else [[7,155],[8,156]] end;
. as $modes |
[[range(11) as $i|[name($i),"DecodeBitMasks",prior($i),[],[],$modes[mode($i)]]]
 + [["extra","Other",0,[],[],[]]],
 ([{key:"extra",value:[true,1,[],[],[]]}]+
 [range(11) as $i|{key:name($i),value:[false,calls($i),
   tests($i)+[[7,9,"e32",["helper","DecodeBitMasks",prior($i)]]],[],[]]}]|from_entries),
 [range(11) as $i|range(calls($i)) as $k|positions($i)[]|
   [name($i),$k,.[0],.[1],"bitmasks",[(if .[1]==155 then "second_bitmasks" else "first_bitmasks" end)]]]]
