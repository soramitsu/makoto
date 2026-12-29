# Source expressions follow the independently matched producer grammar.
def n($x): ["lit",($x|tostring)];
def id($x): ["id",$x];
def x: id("word");
def y: id("bit");
def number($tree): [$tree,"int","int64_t"];
def word($tree;$w): [$tree,"bits(\($w))","uint64_t"];
def flag($tree): [$tree,"bool","bool"];
def operations:
    [word(x;8),word(id("alias");7),word(["bit",x,2];1),
     word(["dynamic_bit",x,n(3)];1),word(["slice",x,n(6),n(2)];5),
     word(["concat",x,y];9),word(["sign_extend",x,n(16)];16),
     word(["zero_extend",x,n(32)];32),word(["xor",y,y];1),
     word(["add_bits",x,n(7)];8),word(["not_vec",y];1),
     word(["lsl",x,n(1)];8),word(["repeat",x,n(2)];16),
     word(n("0b00001010");8),word(id("lst_64b");2),
     word(id("lst_64bv");2),word(id("lst_64bv0");2),
     flag(["eq",x,x]),flag(["ne",n(0),n(5)]),
     flag(["bool","true"]),flag(["not",["bool","false"]]),
     flag(["and",["bool","false"],["bool","true"]]),
     flag(["or",["bool","true"],["bool","true"]]),number(["unsigned",x]),
     number(["unsigned",["slice",x,n(7),["unsigned",y]]]),
     number(["sub",n(2),n(3)]),number(["mul",n(-1),n(3)]),
     number(["add",id("LOG2_TAG_GRANULE"),n(5)]),number(["mul",n(5),n(3)]),
     number(["shl",n(8),n(2)]),number(["mod",n(7),n(3)]),
     number(["div",n(11),n(4)]),number(id("MemOp_LOAD")),
     number(id("MemOp_STORE")),number(id("MemOp_PREFETCH")),
     [n(42),"int","sail_int"]] |
    . + [range(182-length) | number(n(300+.))];
def chosen($k):
    [word(n("0b0");1),word(["bits_zero",5];5),word(["bits_zero",32];32),
     flag(["bool","false"])][if $k==635 then 0 else $k%4 end];
def bound($k):
    if $k>=159 and $k<193 then ["wback",["writes",["bool","true"],["bool","false"]]]
    elif $k%5 < 3 then ["datasize",["writes",n(8),n(16),n(32)]]
    elif $k%5 == 3 then ["selected",["writes",x,x]]
    else ["enabled",["writes",["bool","true"],["bool","false"]]] end;
def selection($k):
    [number(id("datasize")),
     [["zero_extend",x,id("datasize")],"bits('datasize)","sbits"],
     [["repeat",x,["div",id("datasize"),n(8)]],"bits('datasize)","lbits"],
     word(id("selected");8),flag(id("enabled"))][$k%5];
def repeated($name):
    id($name) as $v |
    if $name=="datasize" then number(["add",$v,$v])
    elif $name=="selected" then word(["concat",$v,$v];16)
    else flag(["and",$v,$v]) end;
def arity($k):
    if $k<9 then 4 elif $k<38 then 3 elif $k<40 then 2
    elif $k<137 then 3 else 2 end;
def decoder($k;$ops):
    (($k>=40) and ($k<616)) as $local |
    (if $local then bound($k) else [null,null] end) as [$name,$writes] |
    ["d\($k)",
     {immh:[19,4],imm5:[16,5],imm3H:[19,3],word:[0,8],bit:[4,1]},
     ({alias:["slice",x,n(6),n(0)]} +
        if $local then {($name):$writes} else {} end),
     (if $local then {($name):["z"+$name,$writes,$writes]} else {} end),
     [range(arity($k)) as $j |
      ($k>=616 and $k<639 and $j==0) as $initial |
      (if $k<30 then number(["highest",id("immh")])
       elif $k<39 then number(["lowest",id("imm5")])
       elif $k<40 then number(["div",n(31),["unsigned",id("imm3H")]])
       elif $name=="wback" and $j<2 then flag(id("wback"))
       elif $local and $j==0 then selection($k)
       elif $k<159 and $j==1 then repeated($name)
       elif $k<499 and $j==1 then selection($k)
       elif $initial then chosen($k)
       elif $k>=640 and $k<664 and $j==0 then flag(["in_it"])
       elif $k>=700 and $k<766 and $j==0 then number(["undefined_enum","zundefined_MemOp"])
       elif $k>=766 and $k<771 and $j==0 then word(["simd_imm",y,id("immh"),x];64)
       else $ops[($k+$j)%($ops|length)] end) as $term |
       [(if $k<614 and $j>0 then 1 else 0 end),$j,
        (if $name=="wback" and $j<2 then "tagchecked" else "arg\($j)" end),"zarg\($j)"]+
       $term+[$initial]]];
operations as $ops |
[{MemOp_LOAD:["mem",0],MemOp_STORE:["mem",1],MemOp_PREFETCH:["mem",2],
  lst_64b:n("0b10"),lst_64bv:n("0b01"),lst_64bv0:n("0b11"),LOG2_TAG_GRANULE:n(4)},
 [range(1261) | decoder(.;$ops)]]
