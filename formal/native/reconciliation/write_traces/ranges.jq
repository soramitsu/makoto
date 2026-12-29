# Use all initializer forms. Three intermediate computations are only
# reachable below an alternative. Include repeated and out-of-order fields.
def n($x): ["num",$x];
def f($lo;$width): ["field",$lo,$width];
def arithmetic:
    [["shl",["signed",8,f(0;8)],n(1)],
     ["mul",["sub",n(8),f(1;3)],n(2)],
     ["div",["add",n(3),f(2;2)],n(2)]] +
    [range(20) as $i |
      ([11,7,7,5,4,3,2][$i] // 1) as $w |
      if $i==5 then ["add",f(12;2),f(4;1)]
      elif $i<5 then ["sub",n($i+18),f($i;$w)]
      elif $i<10 then ["mul",f($i;$w),f($i;$w)]
      else ["shl",f($i;$w),n($i)] end];
def initializer($i;$a):
    if $i%3==0 then [["plain",$a[0]],1]
    elif $i%3==1 then [["pair",f(3;1),$a[0],$a[1]],2]
    else [["triple",f(2;1),$a[0],f(3;1),$a[1],$a[2]],3] end;
def trace($i;$ops):
    if $i>=1378 then
        [false,["boolean"],["plain",n(0)],[[$ops[2],n(1)]]]
    else
        [if $i<15 then $ops[0]
         elif $i<268 then $ops[1+(($i-15)%22)]
         elif $i<323 then ["reply","second_shift_tuple",f($i%8;1),n(0)]
         else n($i%59) end,
         n(1),n(2),n(3)][:if $i<706 then 4 else 3 end] as $a |
        initializer($i;$a) as [$start,$skip] |
        [false,["integer"],$start,[$a[$skip:][]|[f(4;1),.]]]
    end;
def binding($i):
    ["decoder\(if $i<15 then $i%3 else $i%680 end)",$i%982,$i,0,0,$i,[],
     [range(if $i>=1378 then 2 elif $i<706 then 4 else 3 end)|["line",.+1]]];
arithmetic as $ops |
[range(1378+44) | trace(.;$ops)] as $traces |
[$traces,[range($traces|length) as $i|binding($i)]]
