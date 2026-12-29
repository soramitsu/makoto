"""Register field projections, exception transfers and control-flow endpoints."""
import re

import inner_enable_paths as paths
from execution_dimensions import abi, check

TAKE = "AArch64_TakeException"
DEBUG = TAKE+"InDebugState"
STOP = "EndOfInstruction"
EXTRA = (TAKE,DEBUG,STOP,"EDSCR_read","ThisInstrAddr","ExceptionSyndrome")
GETTER = """uint64_t z_get_BANK_Type_NAME(struct zBANK_Type zv)
{
  __label__ end_function_1, end_block_exception_2;
  uint64_t zcbz31;
  uint64_t zgaz31;
  zgaz31 = zv.zbits;
  zcbz31 = (safe_rshift(UINT64_MAX, 64 - WIDTH) & (zgaz31 >> INT64_C(OFFSET)));
end_function_1: ;
  return zcbz31;
end_block_exception_2: ;
  return UINT64_C(0xdeadc0de);
}"""


def registers(s,model,spans):
    fields = {}
    for bank,parts in paths.FIELDS.items():
        n = 32 if bank=="EDSCR" else 64
        decl, = re.findall(r"^bitfield "+bank+r"_Type : bits\("+str(n)+r"\) =\s*\{([^}]*)}",s,re.M)
        for key,(low,width) in parts.items():
            pos, = re.findall(r"\b"+key+r" : (\d+)\.\.(\d+)",decl)
            check(pos==(str(low+width-1),str(low)),"wrong Sail field")
            name = "z_get_"+bank+"_Type_"+key
            template = (GETTER.replace("BANK",bank).replace("NAME",key)
                        .replace("WIDTH",str(width)).replace("OFFSET",str(low)))
            abi.census.correspond(template.encode(),model[spans[name]])
            fields[name] = [low,width]
    return fields


def load(text,model,spans):
    def read(k):
        if k=="HaveEL":
            v, = re.findall(r"^function HaveEL\(el\) = true$",text,re.M)
            return v
        v, = re.findall(r"^function "+k+r" [^=\n]+ = \{.*?^}",text,re.M|re.S)
        return v
    keys = paths.HELPERS+EXTRA
    sail = {k:read(k) for k in keys}
    c = {k:model[spans["z"+k]].decode() for k in keys}
    p = paths.PRIORITY
    check(read("__IMPDEF_boolean").split()==
          "function __IMPDEF_boolean x = { return(ImpDefBool(x)) }".split() and
          read("ImpDefBool").count(p)==1 and
          "else if x == "+p+" then {\n        return(false)" in read("ImpDefBool"),
          "implementation priority")
    return sail,c,registers(text,model,spans)


def boundary(sail,c):
    def same(k,s):
        check(sail[k].split()==("function "+k+" "+s).split(),"different Sail "+k)
    same("EDSCR_read","""() = {
        r : EDSCR_Type = _EDSCR;
        r.bits[30 .. 29] = Slice(MDCCSR_EL0.bits, 29, 2);
        return(r)
    }""")
    same("ThisInstrAddr","""N = {
        assert(N == 64 | N == 32 & UsingAArch32());
        return(_PC[N - 1 .. 0])
    }""")
    same("ExceptionSyndrome","""exceptype = {
        r : ExceptionRecord = undefined;
        r.exceptype = exceptype;
        r.syndrome = Zeros(25);
        r.syndrome2 = Zeros(24);
        r.vaddress = Zeros(64);
        r.ipavalid = false;
        r.NS = 0b0;
        r.ipaddress = Zeros(56);
        r.paddress.paspace = __UNKNOWN_PASpace();
        r.paddress.address = __UNKNOWN_bits(56);
        r.trappedsyscallinst = false;
        return(r)
    }""")
    check("zghz33691.zexceptype = zexceptype;" in c["ExceptionSyndrome"] and
          "zghz33691.zsyndrome = UINT64_C(0b"+"0"*25+");" in c["ExceptionSyndrome"] and
          "return zghz33691;" in c["ExceptionSyndrome"],"wrong syndrome initializer")
    # Check the two read results symbolically. EDSCR[30:29]
    # may change. Neither STATUS nor SDD intersects those bits.
    ins = paths.ir.parse("zEDSCR_read",c["EDSCR_read"])[2]
    assignment = []
    for st in ins:
        if st[0]=="assign":
            assignment.append(st[1])
    check(assignment.count("zghz31121")==1 and assignment.count("zghz31121.zbits")==1 and
          "zghz31121 = z_EDSCR;" in c["EDSCR_read"] and
          "return zghz31121;" in c["EDSCR_read"],"wrong debug register read")
    eval_path = paths.ir.Reader
    class Read(eval_path):
        def store(self,key,v):
            if key.endswith(".zbits"):
                check(key=="zghz31121.zbits","other field")
                self.env["zghz31121"] = v
            else:
                super().store(key,v)

        def expr(self,e):
            if e[0]=="string":
                return e[1]
            if e==("var","zghz31121.zbits"):
                return self.env["zghz31121"]
            return super().expr(e)

        def call(self,k,args):
            if k=="vector_update_subrange_lbits":
                check(args[:3]==(("width",32,"initial"),30,29),"debug register patch")
                return "patched"
            if k=="vector_subrange_lbits":
                check(args==(("width",64,"pc"),63,0),"return address selection")
                return "selected"
            if k=="eq_int":
                return args[0]==args[1]
            if k=="sub_int":
                return args[0]-args[1]
            if k=="sail_assert":
                check(args[0]=="true","address precondition")
                return "UNIT"
            return super().call(k,args)

        def trace(self,pc,end):
            while pc<end:
                st = self.ins[pc]
                pc += 1
                op = st[0]
                if op=="declare":
                    self.env[st[1]] = None
                elif op=="assign":
                    self.store(st[1],self.expr(st[2]))
                elif op=="test":
                    if not self.expr(st[1]):
                        pc = st[2]
                elif op=="jump":
                    check(st[1]>=pc,"jump")
                    pc = st[1]
                elif op=="eval":
                    self.expr(st[1])
                elif op=="return":
                    return self.expr(st[1])
                else:
                    raise ValueError("unexpected "+op)
    a = Read(ins,(),False,False,False)
    a.env.update({"z_EDSCR":"initial","zMDCCSR_EL0.zbits":"m"})
    check(a.trace(0,len(ins))=="patched","debug register")
    _,args,code = paths.ir.parse("zThisInstrAddr",c["ThisInstrAddr"])
    b = Read(code,args,False,False,False)
    b.env.update(z_PC="pc",zN=64)
    b.trace(0,len(code))
    check(b.env[args[0][1]]=="selected","address")


def interruption(s,c):
    check(s[STOP].split()=="function EndOfInstruction () = { throw(Error_ExceptionTaken()) }".split(),
          "Sail exit")
    end = paths.ir.parse("z"+STOP,c[STOP])[2]
    check(len(end)==12 and end[3]==("eval",("call","zError_ExceptionTaken",
            (("ref","zgaz3123"),("var","UNIT")))) and
          end[4]==("eval",("call","COPY:zexception",
            (("var","current_exception"),("var","zgaz3123")))) and
          end[5]==("assign","have_exception",("var","true"),False) and
          end[8]==("jump",11) and end[11]==("return",("var","UNIT")),"exception throw")
    proof = {}
    for k in (DEBUG,TAKE):
        text = s[k]
        check(text.endswith("    EndOfInstruction()\n}") and
              text.count("return(")==int(k==TAKE) and
              (k==DEBUG or (DEBUG+"(target_el, exception_in);\n        return()") in text),
              "possible normal source return")
        ins = paths.ir.parse("z"+k,c[k])[2]
        pending = [(0,False)]
        reached,exits,forced = set(),set(),set()
        while pending:
            pc,raised = pending.pop()
            if (pc,raised) in reached:
                continue
            reached.add((pc,raised))
            st = ins[pc]
            op = st[0]
            if op=="return":
                check(raised,"possible normal generated return")
                exits.add(pc)
                continue
            if op=="assign":
                check(st[1]!="have_exception","exception latch changed")
                if st[2][0]=="call" and st[2][1] in ("z"+STOP,"z"+DEBUG):
                    callee = st[2][1][1:]
                    check(callee==STOP or k==TAKE,"recursive exit")
                    forced.add(callee)
                    raised = True
            if op=="jump":
                check(st[1]>pc,"jump")
                pending.append((st[1],raised))
            elif op=="test" and st[1]==("var","have_exception"):
                pending.append((pc+1,True))
                if not raised:
                    pending.append((st[2],False))
            else:
                if op=="test":
                    check(st[2]>pc,"test")
                    pending.append((st[2],raised))
                pending.append((pc+1,raised))
        check(len(exits)==1 and forced==({STOP,DEBUG} if k==TAKE else {STOP}),"exit coverage")
        proof[k] = [len(ins),len(reached),list(exits),sorted(forced)]
    return proof
