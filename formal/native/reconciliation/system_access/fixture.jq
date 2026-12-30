# A synthetic 32-arm permission match and two resolved helper bodies.
# The parser's labels are checked independently of the resolved jumps.
def binary($i;$width):
    if $width==0 then "" else binary(($i/2|floor);$width-1)+($i%2|tostring) end;
def v($x): ["var",$x];
def lit($x): ["lit",($x|tostring)];
def assign($x;$e): ["assign",$x,$e,false];
def call($k;$x): ["call",$k,[$x]];
def unit($k): call($k;v("UNIT"));
def uint($n): call("UINT64_C";lit($n));
def dst: "zcbz32402";
def head:
    [["declare",dst,"bool"]]+[range(5)|["declare","t\(.)","uint64_t"]]+
    [range(5) as $i |
     assign("t\($i)";["|",["<<",v(if $i==0 then "zread" else "t\($i-1)" end),lit([2,3,4,4,3][$i])],
          v(["zop0","zop1","zcrn","zcrm","zop2"][$i])])];
def reply($i):
    if $i==1 then ["PSTATE.EL == EL0",["==",v("zPSTATE.zEL"),v("zEL0")]]
    elif $i==2 then ["PSTATE.EL == EL3",["==",v("zPSTATE.zEL"),v("zEL3")]]
    elif $i==3 then ["__IMPDEF_boolean(\"\")",call("z__IMPDEF_boolean";["string","\"\""])]
    elif $i==31 then ["false",v("false")]
    else ["true",v("true")] end;
def pattern($i):
    if $i==31 then "_"
    elif $i==0 then "["+((["_"]+[range(16)|"bitzero"])|join(", "))+"]"
    else "0b"+binary($i;17) end;
def table: [range(32) as $i|[pattern($i),reply($i)[0]]];
def source:
    "function CheckTransactionalSystemAccess (op0, op1, crn, crm, op2, read) = {\n"+
    "    match ((((read @ op0) @ op1) @ crn) @ crm) @ op2 {\n"+
    (table|map("      \(.[0]) => {\n          return(\(.[1]))\n      }")|join(",\n"))+"\n    }\n}";
def labels:
    "fn\n  __label__ "+(([range(32)|"case_\(.)"]+["finish_match_1","end_function_2","end_block_exception_3"])|join(", "))+";\n"+
    ([range(32) as $i|
     "\n  {\n    __label__ cleanup_\($i), end_cleanup_\($i);\n    ...\n"+
     "    goto cleanup_\($i);\n    /* unreachable after return */\n    goto finish_match_1;\n"+
     "    goto end_cleanup_\($i);\n  cleanup_\($i): ;\n    goto end_function_2;\n"+
     "  end_cleanup_\($i): ;\n  }\ncase_\($i): ;"]|join(""))+
    "\nfinish_match_1: ;\n\nend_function_2: ;\n  return zcbz32402;\nend_block_exception_3: ;\n\n  return false;\n}";
def mask:
    ["&",["call","safe_rshift",[v("UINT64_MAX"),["-",lit(64),lit(16)]]],
         [">>",v("t4"),call("INT64_C";lit(0))]];
def permission:
    (11+31*10+5+1) as $ret |
    ["bool",[],head+[range(32) as $i|(11+10*$i) as $pc|
     ($pc+(if $i==31 then 5 else 10 end)) as $next|
     (if $i<31 then
        assign("key";if $i==0 then mask else v("t4") end),
        assign("test";["==",v("key"),uint(if $i==0 then "0x0000" else pattern($i) end)]),
        ["test",["not",v("test")],$pc+5],["jump",$next],["jump",$pc+5]
      else empty end),
     assign(dst;reply($i)[1]),["jump",$next-1],["jump",$ret],["jump",$next],["jump",$ret]
    ] + [["eval",call("sail_match_failure";["string","\"CheckTransactionalSystemAccess\""])],
         ["return",v(dst)],["return",v("false")]]];
def conjunction($i;$test;$expr):
    ["test",v($test),$i+3],assign("r";$expr),["jump",$i+4],assign("r";v("false"));
def branch:
    ["unit",[],[
       assign("a";unit("zHaveBTIExt")),assign("b";unit("zUsingAArch32")),
       conjunction(2;"a";call("not";v("b"))),
       assign("u";["call","sail_assert",[v("r"),["string","\"location\""]]]),
       conjunction(7;"zInGuardedPage";["!=",v("zPSTATE.zBTYPE"),uint("0b00")]),
       conjunction(11;"r";call("not";v("zBTypeCompatible"))),
       assign("h";unit("zHalted")),conjunction(16;"r";call("not";v("h"))),
       ["test",v("r"),23],assign("u";unit("zAArch64_BranchTargetException")),["jump",24],assign("u";v("UNIT")),
       assign("br";unit("zAArch64_ExecutingBROrBLROrRetInstr")),assign("bti";unit("zAArch64_ExecutingBTIInstr")),
       ["test",v("br"),29],assign("r";v("true")),["jump",30],assign("r";v("bti")),
       assign("n";call("not";v("r"))),["test",v("n"),33],assign("zBTypeNext";uint("0b00")),["return",v("UNIT")]
    ]];
def slices($i;$rows):
    [$rows[] | if $i==0 then "instr[\(.[0]+.[1]-1) .. \(.[1])]"
        else "safe_rshift(UINT64_MAX, 64 - \(.[0])) & (zinstr >> INT64_C(\(.[1]))" end]|join("\n");
def syndrome($i):
    [[21,20,20,19],[19,17,7,5],[16,14,18,16],[13,10,15,12],[9,5,4,0],[4,1,11,8]] as $fields|
    if $i==0 then
        "24 => { ExceptionSyndrome(Exception_SystemRegisterTrap)\n"+
        ([$fields[]|"except.syndrome[\(.[0]) .. \(.[1])] = instr[\(.[2]) .. \(.[3])]"]|join("\n"))+
        "\nexcept.syndrome[0] = Bit([instr[21]]) },"
    else
        "INT64_C(24));\n        zgsz315742 = eq_int(zghz317495, zghz317529)\nif (!(zgsz315742))\n"+
        "zExceptionSyndrome(zException_SystemRegisterTrap) zThisInstr(UNIT)\n"+
        ([$fields[]|
         "r = zghz317490.zsyndrome; safe_rshift(UINT64_MAX, 64 - \(.[0]-.[1]+1)) & (zinstrshadowz3390 >> INT64_C(\(.[3]))) "+
         "UINT64_C(25) INT64_C(\(.[0])) INT64_C(\(.[1])) UINT64_C(\(.[0]-.[1]+1)) "+
         "vector_update_subrange_lbits( CONVERT_OF(fbits, lbits) zghz317490.zsyndrome = zcopy;"]|join("\n"))+
        "\nr = zghz317490.zsyndrome; UINT64_C(1) & (zinstrshadowz3390 >> INT64_C(21)) update_fbits( zBit( "+
        "UINT64_C(25) INT64_C(0) update_lbits( zghz317490.zsyndrome = zcopy; goto finish_match_"
    end;
def bodies($i):
    reduce (.orders[]|select(.[0]==$i)) as $row ({};.[$row[1]]+=($row[2]|join("\n"))+"\n") |
    .AArch64_ExecutingBROrBLROrRetInstr+=slices($i;[[7,25],[5,16],[4,21]]) |
    .AArch64_ExecutingBTIInstr+=slices($i;[[10,22],[10,12],[5,0],[4,8],[3,5]]) |
    .AArch64_SystemAccessTrapSyndrome=syndrome($i) |
    if $i==0 then .CheckTransactionalSystemAccess=source | .AArch64_CheckSystemAccess=($gate|rtrimstr("\n"))
    else .CheckTransactionalSystemAccess=labels |
        .AArch64_ExecutingBTIInstr+="\nUINT64_C(1) & (zop2_1 >> INT64_C(0)"
    end;
{source:source,table:table,s:bodies(0),c:bodies(1),permission:permission,branch:branch}
