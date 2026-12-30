# A local selector used through an alias. The two names at the end
# are a primary decoder field and an external constant.
if $mode == "consumers" then
  [[{zsizze:[20,2]}, {Known:["num",1]},
    {term:["add",["id","sel"],["id","size"]],
     sel:["writes",["lit","0"],["id","Known"]]},
    {result:[24],term:[17],sel:[5,12]},
    [[0,2,"result",["id","term"]],[1,2,"result",["id","sel"]]]]]
elif $mode == "prefixes" then
  [["sel","zsel",[[5,1],[12,3]],[[0,2,17,["result","term"]]],
    ["int zsel;","zsel = 0;","zsel2 = 0;","zsel = 1;","f(zsel);"],[]],
   ["wback","zwback",[[0,1],[13,6]],[[0,5,6,["tagchecked"]]],
    ["bool zwback;","zwback = true;","if (zwback) {","ztagchecked = true;",
     "}","ztagchecked = false;","zwback = false;"],[3,5]],
   ["scale","zs",[[0,1]],[[0,2,5,["shift"]]],
    (["RECREATE(sail_int)(&zs);","f(&zs);"] +
     [range(4)|"COPY(sail_int)(&zt\(.), zs);","b = eq_int(zt\(.), k);"] +
     ["COPY(sail_int)(&result, zs);"]),[]]]
elif $mode == "inventory" then
  [range(3386) as $i | .[$i] as [$trace,$needs] |
   ["zdecode_Test",0,(if $i<2810 then $i else -1 end),"x","zx",
    [[[[["eq"],true,3,6]],7,10,["undefined_enum","zundefined_Test"],[["fp16"]]]],
    $trace,$needs]]
else error("unknown mode") end
