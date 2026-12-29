# Include shared shapes, direct fields, literal selectors, two shifts,
# a prior helper, skipped requests and nonzero ticket/position offsets.
def decoder($i): "decoder_\($i)";
def field($lo;$width): "(.field ⟨\($lo),\($width),by decide,by decide⟩)";
def packed($a;$b): "(.join \($a) \($b))";
def assemble($xs): ".simd "+($xs|map("(.assembled "+.+" (by decide))")|join(" "));
def sample($i):
  (if $i<22 then $i%6 else 6 end) as $shape |
  ($shape==0) as $lit | ($shape%2==1) as $join |
  (if $lit then "0b0" else "op" end) as $op |
  (if $lit then "UINT64_C(0b0)" else "zop" end) as $cop |
  (if $join then "(hi @ mid) @ lo" else "imm" end) as $arg |
  (if $join then "zpacked" else "zimm" end) as $carg |
  (if $join then "ztmp = (zhi << 3) | zmid;\nzpacked = (ztmp << 3) | zlo;\n" else "" end) as $assign |
  {key:decoder($i),event:(if $i<22 then 0 else 1 end),
   source:"let imm64 : bits(64) = AdvSIMDExpandImm(\($op), cmode, \($arg));",
   code:($assign+"zimm64 = zAdvSIMDExpandImm(\($cop), zcmode, \($carg));\nif (have_exception) {  goto end_block_exception_82;  }\nend_block_exception_82: ;\nreturn UNIT;\n}\n"),
   fields:{op:[$shape,1],cmode:[8,4],imm:[16,8],hi:[22,2],mid:[19,3],lo:[16,3]},
   terms:[(if $lit then ["bits",1,0] else ["field",$shape,1] end),["field",8,4],
     (if $join then ["join",3,["join",3,["field",22,2],["field",19,3]],["field",16,3]]
      else ["field",16,8] end)],
   syntax:[(if $lit then "(.literal 1 0 (by decide))" else field($shape;1) end),field(8;4),
     (if $join then packed(packed(field(22;2);field(19;3));field(16;3)) else field(16;8) end)],
   args:[$op,"cmode",$arg], actual:[$cop,"zcmode",$carg]};
[range(27)|sample(.)] as $all |
{records:([$all[]|{key:.key,value:[.source,.code,.fields]}]|from_entries),
 guards:([["skip",0,0,0,"other"]]+[$all[22:][]|[.key,0,0,0,"simd"]]),
 requests:([["skip","other",0,[],[],[]]]+
    [$all[]|[.key,"AdvSIMDExpandImm",.event,.args,.actual,.terms]]),
 events:([$all[]|{key:.key,value:[false,1,
   ((if .event==1 then [[1,1,"e0",["helper","different",0]]] else [] end)+
    [[2,2,(if .event==1 then "e32" else "e212" end),["helper","AdvSIMDExpandImm",.event]]]),[],[]]}]|from_entries),
 positions:([["skip",0,0]]+[$all[:22][]|[.key,0,3]]),
 rules:([".other"]+[$all[:22][]|assemble(.syntax)])}
