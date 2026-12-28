# The counts match the published populations. Names and values are synthetic.
def x: ["field",1,3];
def y: ["field",6,1];
def one: ["num",1];
def zero: ["num",0];
def history($i):
    ["reply","condition"] as $gate |
    ["eq",x,one] as $q | ["eq",$q,zero] as $no |
    $terms[$i % 25] as $a | ["num",$i % 274] as $b |
    [ [[one,$a]], [[$q,$a],[$no,$b]],
      [[$q,$a],[["and",$no,y],$b],[["and",$no,["eq",y,zero]],zero]]
    ][$i%3] + [[y,$b]] |
    if $i%2==1 then map(.[0] |= if .==one then $gate else ["and",$gate,.] end) else . end |
    [.,[["integer"],["boolean"],["bits",x],["enum","Mode"]][$i%4]];
def path($i):
    [["error","Example","n","source"],["failed","source"],["compatible",x],
     ["helper","h",2],["require",y,"msg\"location"]] as $actions |
    [[range(0;if $i<3439 then 2 else 1 end) as $j |
      [$terms[$i%25],$actions[($i+$j)%5]]],
     if $i<75 then [[$i,x,"src/test"]] else [] end];
def vl($k;$base):
    [$k,"unit",[range(5) as $j | [[128,256,512,1024,2048][$j],$base+$j]]];
def tree($i):
    if $i==0 then vl("VL";0)
    elif $i==1 then vl("SVL";0)
    else
        [if $i==6 or $i==7 then "fltsize" else "esize" end,"assert",
         [range(if $i==8 then 6 elif $i==4 then 3 else 4 end) as $j |
          [[8,16,32,64,128,256][$j],
           if $i==8 then ["idxdsize","assert",[[64,2*$j],[128,2*$j+1]]]
           elif $i<4 then vl("VL";5*$j)
           else $j end]]]
    end;
def selector($i):
    tree($i) as $left |
    [["VL","SVL","joined","joined","size","size","size","size","insert"][$i],
     $left,if $i==8 then ($left | .[2] |= .[:4]) else $left end,
     if $i<2 or $i==8 then null
     else [($i==4 or $i==5),["integer"],["plain",["num",8]],[[["field",$i,1],["num",16]]]] end,
     [5,5,20,20,3,4,4,4,8][$i]];
if $mode=="project" then [range(3386) | history(.)]
elif $mode=="paths" then [range(3909) | path(.)]
elif $mode=="selectors" then
    [foreach (range(9) as $i | selector($i) as $row |
              range([1709,6,18,1,4,16,13,1,1][$i]) | $row) as $r
             (0; .+$r[4]; $r+[.-$r[4]])]
else error("unknown fixture") end
