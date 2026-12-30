# Synthetic caller bindings, independently ordered history and trace table.
def key($t): if $t then "t32_carry" else "a32_carry" end;
def selector($s): if $s then "second" else "first" end;
def field($s): if $s then "carry" else "imm32" end;
def reply($t;$s): selector($s)+"_"+key($t);
def history($t;$s;$z):
  (if $t then ["concat",["concat",["id",$z+"i"],["id",$z+"imm3"]],["id",$z+"imm8"]]
   else ["id",$z+"imm12"] end) as $payload |
  ["writes",(if $s then ["lit","0b0"] else ["bits_zero",32] end),
   [selector($s),[key($t),$payload,["carry"]]]];
def trace($t;$s):
  (if $s then 1 else 32 end) as $n |
  (if $t then ["join",8,["join",3,["field",26,1],["field",12,3]],["field",0,8]]
   else ["field",0,12] end) as $payload |
  [true,["bits",["num",$n]],["plain",["bits",$n,0]],
   [[["num",1],["reply",reply($t;$s),$payload,["reply","carry"]]]]];
[range(17) as $i | ($i<9) as $t | (true,false) as $s |
  ["zdecode_case_"+($i|tostring),0,(if $s then 0 else 1+($i%2) end),
   field($s),"z"+field($s)] as $base |
  [( $base + [(if $t then 29 else 27 end)+(if $s then 0 else 1 end),
                  ["carry",reply($t;$s),"ConditionPassed"],[[0],[$i+7]]] ),
   ( $base + ["",history($t;$s;""),history($t;$s;"z"),"writes"] )]] as $rows |
[($rows|map(.[0])),($rows|map(.[1])|reverse),
 ([range(27)|null]+[(false,true) | . as $t | trace($t;true),trace($t;false)])]
