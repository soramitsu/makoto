# The ABI prelude is a separate input from the pinned model reader.
("struct ProcState = {\n  nRW : bits(1),\n  T : bits(1),\n  IT : bits(8),\n}\n"+
 .isa+"\nenum InstrSet = {InstrSet_A64, InstrSet_A32, InstrSet_T32}\n"+
 "function HaveAArch32() = true\nlet aarch32 : bool = PSTATE.nRW == 0b1;\n") as $sail |
(["",.scalar[],"zz5vecz8z5boolz9 zFeatureImpl;","struct zexception *current_exception = NULL;",
  "struct zFPCR_Type zFPCR;",
  (.layouts[] | select(.!="struct zz5vecz8z5boolz9") |
   if startswith("enum") then .+" { A, B };"
   elif .=="struct zexception" then .+" {\n  int kind;\n};"
   else .+" { int flags; };" end),
  (.functions[] | "uint64_t z"+.+"(uint64_t value);"),""] | join("\n")) as $model |
{model:$model,sail:$sail,abi:"/* ABI from reader */\n",
 features:["A","B","C","D","FEAT_AA64EL0","FEAT_AA64EL1","FEAT_AA64EL2","FEAT_AA64EL3"]}
