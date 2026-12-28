# Single calls and five-way VL cases occupy different ordinal ranges.
def id($i): ("000" + ($i | tostring))[-4:];
def arity($i): if $i<36 then 1 elif $i<1867 then 5 elif $i==1867 then 3 else 1 end;
def headers: [foreach range(3909) as $i
    (0; .+arity($i);
     ["dec"+id($i),"fn"+id($i),.-arity($i),arity($i),($i>3000),
      if arity($i)==1 then null else 0 end])];
def calls: [ .[:64][] as $row |
    range($row[3]) as $i | ($row[2]+$i) as $j |
    [$j,$row[0],$i,$row[1],$j%80,$j%80,"count","count",
     if $row[3]==1 then 0 else [128,256,512,1024,2048][$i] end,
     8,64,if $i==0 then "false" else "true" end]];
def events: map({key:.[0], value:[.[4],.[3],[[31,49,"e5",["error","Undefined","","path.sail"]]],[],[]]}) | from_entries;
def tails: map(. as $row | {key:.[0], value:[range($row[3]) | [$row[1],["clear","finish"],[]]]}) | from_entries;
def banks: [[128,256,512,1024,2048][] as $v | [8,16,32,64][] as $w |
            [$v,$w,[range(32) | [. % (1+$v/$w),. % (1+$v/$w)]]]];
headers | if $mode=="chain" then [.,calls,events,tails] else [calls,banks] end
