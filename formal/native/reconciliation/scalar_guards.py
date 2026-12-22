"""Read the throwing paths that justify narrow immediate domains."""
from hashlib import sha256
import re

from scalar_inputs import abi, check

TEST = {
    "immh":('immh == 0b0000','zimmh == UINT64_C(0x0)'),
    "imm3H":('imm3H == 0b000','zimm3H == UINT64_C(0b000)'),
    "imm5":('size > 3',None),
}
LOW = """RECREATE(sail_int)(&zghz31);
{ RECREATE(lbits)(&zghz32);
  CONVERT_OF(lbits,fbits)(&zghz32,zimm5,UINT64_C(5),true);
  zLowestSetBit(&zghz31,zghz32);
}
{ __label__ case_1,finish_match_2;
  RECREATE(sail_int)(&zghz33);
  COPY(sail_int)(&zghz33,zghz31);
  { bool zgaz31;
    { RECREATE(sail_int)(&zghz34);
      CONVERT_OF(sail_int,mach_int)(&zghz34,INT64_C(3));
      zgaz31=gt(zghz33,zghz34); }"""


def digest(bs):
    return sha256(bs).hexdigest()


def code_guard(gate,sail,code):
    condition,test = TEST[gate]
    main = sail[:sail.index("execute_")]
    prefix = "if "+condition+" then {"
    check(main.count(prefix) == 1,"different Sail test")
    i = main.index(prefix)
    if gate == "imm5":
        check(main[:i].rstrip().endswith("let 'size = LowestSetBit(imm5);"),"wrong scan")
    raw = " ".join(main[i:main.index("}",i)+1].split())
    error = raw[len(prefix)+1:-2]
    if error == "throw(Error_Undefined())":
        exception = "zError_Undefined(&zgaz32,UNIT);"
    else:
        alias = {"immh":"asimdimm","imm3H":"Related encodings"}[gate]
        check(error == 'throw(Error_See("'+alias+'"))',"different source exception")
        exception = 'zError_See(&zgaz32,"'+alias+'");'
    before = code[:code.index("zexecute_")]
    if gate == "imm5":
        mark = before.index("zLowestSetBit(")
        start = before.rindex("RECREATE(sail_int)",0,mark)
        skeleton = LOW
    else:
        mark = before.index("("+test+")")
        start = before.rindex("bool ",0,mark)
        skeleton = "bool zgaz31; zgaz31=("+test+");"
    end = before.index(" = UNIT;  }",mark)+len(" = UNIT;  }")
    body = before[start:end]
    location, = re.findall(r'COPY\(sail_string\)\(throw_location, ("src/instrs(?:32|64).sail:[0-9.-]+")\);',body)
    label, = re.findall(r"goto (end_block_exception_\d+);",body)
    check(code.endswith(label+": ;\n\n  return UNIT;\n}"),"not a decoder exception exit")
    skeleton += """unit zgsz31;
      if (zgaz31) {
        struct zexception zgaz32;
        CREATE(zexception)(&zgaz32);""" + exception + """
        COPY(zexception)(current_exception,zgaz32); have_exception=true;
        COPY(sail_string)(throw_location,"""+location+""");
        KILL(zexception)(&zgaz32); goto end_block_exception_1;
        KILL(zexception)(&zgaz32);
      } else {zgsz31=UNIT;}"""
    abi.census.correspond(skeleton.encode(),body.encode())
    return (gate,error,digest(body.encode()))


def constants(text,model):
    for name,typ,source,dest,val in (("LOG2_TAG_GRANULE","int(4)","int64_t","INT64_C","4"),
                    ("lst_64b","bits(2)","uint64_t","UINT64_C","0b10"),
                    ("lst_64bv","bits(2)","uint64_t","UINT64_C","0b01"),
                    ("lst_64bv0","bits(2)","uint64_t","UINT64_C","0b11")):
        check(text.count(f"let {name} : {typ} = {val}\n") == 1,"changed constant")
        token = ("z"+name+" = ").encode()
        start = model.index(token)
        check(model.count(token) == 1 and (source+" z"+name+";").encode() in model,"bad global")
        block = model[model.rindex(b"\n\n",0,start):model.index(b"\n}",start)]
        block = re.sub(rb"\nlet_end_\d+: ;$",b"",block)
        abi.census.correspond(f"{source} zgsz31; zgsz31={dest}({val}); z{name}=zgsz31;".encode(),block)
    check("enum MemOp = {MemOp_LOAD, MemOp_STORE, MemOp_PREFETCH}" in text and
          b"enum zMemOp { zMemOp_LOAD, zMemOp_STORE, zMemOp_PREFETCH };" in model,
          "wrong memory operation enumeration")
    check("function InITBlock () = {\n    if CurrentInstrSet() == InstrSet_T32 then {\n"
          "        return(PSTATE.IT[3 .. 0] != 0b0000)\n    } else {\n"
          "        return(false)\n    }\n}" in text,"IT state")
    for direction,name,start,end,no_bit in (("inc","Lowest","0","('N - 1)","'N"),
                                            ("dec","Highest","('N - 1)","0","negate(1)")):
        check(f"function {name}SetBit x = {{\n"
              f"    foreach (i from {start} to {end} by 1 in {direction}) {{\n"
              "        if [x[i]] == 0b1 then {\n            return(i)\n        };\n"
              "        ()\n    };\n    return("+no_bit+")\n}" in text,"different bit scan")


def scan(high):
    cmp,op,last = ("<","-","CONVERT_OF(sail_int,mach_int)(&zghz36,INT64_C(-1));"
                              ) if high else (">","+","length_lbits(&zghz36,zx);")
    bound = """int64_t zgsz3X; {
        RECREATE(sail_int)(&zghz31); length_lbits(&zghz31,zx);
        { RECREATE(sail_int)(&zghz32); CONVERT_OF(sail_int,mach_int)(&zghz32,INT64_C(1));
          RECREATE(sail_int)(&zghz33); sub_int(&zghz33,zghz31,zghz32);
          zgsz3X=CONVERT_OF(mach_int,sail_int)(zghz33); }
    }""".replace("3X","3"+("1" if high else "2"))
    zero = "int64_t zgsz3X; { zgsz3X=INT64_C(0); }".replace("3X","3"+("2" if high else "1"))
    return ("""void z"""+("Highest" if high else "Lowest")+"""SetBit(sail_int *zcbz31,lbits zx) {
    __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4,end_function_5;
    { """+(bound+zero if high else zero+bound)+"""
      int64_t zgsz33; { zgsz33=INT64_C(1); }
      { __label__ for_start_6,for_end_7; int64_t zi; zi=zgsz31;unit zgsz34;
        for_start_6:; {
          if ((zi """+cmp+""" zgsz32)) goto for_end_7;
          { bool zgaz31; {
              uint64_t zgaz32; {
                fbits zgaz33; {
                  RECREATE(sail_int)(&zghz34); CONVERT_OF(sail_int,mach_int)(&zghz34,zi);
                  zgaz33=bitvector_access(zx,zghz34);
                }
                zgaz32=UINT64_C(0b0); zgaz32=update_fbits(zgaz32,INT64_C(0),zgaz33);
              }
              zgaz31=(zgaz32==UINT64_C(0b1));
            }
            unit zgsz35; if(zgaz31) {
              __label__ cleanup_8,end_cleanup_9;
              RECREATE(sail_int)(&zghz35); CONVERT_OF(sail_int,mach_int)(&zghz35,zi);
              COPY(sail_int)((*(&zcbz31)),zghz35);
              goto cleanup_8;goto end_cleanup_9;
              cleanup_8:; goto end_function_3; end_cleanup_9:;
            } else {zgsz35=UNIT;}
          }
          zgsz34=UNIT; zi=(zi """+op+""" zgsz33); goto for_start_6;
        } for_end_7:;
      }
      unit zgsz36;zgsz36=UNIT;
    }
    RECREATE(sail_int)(&zghz36);"""+last+"""
    COPY(sail_int)((*(&zcbz31)),zghz36);
    goto cleanup_1;goto end_cleanup_2;
    cleanup_1:; goto end_function_3; end_cleanup_2:;
    end_function_3:;goto end_function_5;end_block_exception_4:;goto end_function_5;
    end_function_5:;
    }""")


IT = """bool zInITBlock(unit zgsz31) {
  __label__ end_function_1,end_block_exception_2;
  bool zcbz31; bool zgaz31; {
    enum zInstrSet zgaz32; zgaz32=zCurrentInstrSet(UNIT);
    zgaz31=eq_zInstrSet(zgaz32,zInstrSet_T32); }
  if (zgaz31) {
    __label__ cleanup_3,end_cleanup_4;
    bool zgaz33; {uint64_t zgaz34; { uint64_t zgaz35; zgaz35=zPSTATE.zIT;
       zgaz34=(safe_rshift(UINT64_MAX,64-4)&(zgaz35>>INT64_C(0))); }
       zgaz33=(zgaz34!=UINT64_C(0x0));}
    zcbz31=zgaz33;goto cleanup_3;goto end_cleanup_4;
    cleanup_3:;goto end_function_1;end_cleanup_4:;
  } else {
    __label__ cleanup_5,end_cleanup_6;
    zcbz31=false;goto cleanup_5;goto end_cleanup_6;
    cleanup_5:;goto end_function_1;end_cleanup_6:;
  }
  end_function_1:;return zcbz31;
  end_block_exception_2:;return false;
}"""
UNDEFINED = """enum zMemOp zundefined_MemOp(unit zgsz31) {
  __label__ end_function_1,end_block_exception_2;
  enum zMemOp zcbz31; zcbz31=zMemOp_LOAD;
  end_function_1:;return zcbz31;end_block_exception_2:;return zMemOp_LOAD;
}"""


def helpers(text,model,spans):
    constants(text,model)
    ids = {}
    for k,s,needle,changed in [
        ("zInITBlock",IT,b"64 - 4",b"64 - 3"),
        ("zLowestSetBit",scan(False),b"zi + ",b"zi - "),
        ("zHighestSetBit",scan(True),b"zi - ",b"zi + "),
        ("zundefined_MemOp",UNDEFINED,b"zMemOp_LOAD",b"zMemOp_STORE")]:
        body = model[spans[k]]
        ids[k] = digest(body)
        abi.census.correspond(s.encode(),body)
        check(needle in body,"missing control")
        try:
            abi.census.correspond(s.encode(),body.replace(needle,changed))
        except ValueError:
            continue
        raise ValueError("accepted changed "+k)
    return ids
