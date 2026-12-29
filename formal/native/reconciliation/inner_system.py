"""Check register-access requests, transactional permissions and syndrome fields."""
from collections import Counter
import json
from pathlib import Path
import re

import terminal_boot as fb
from inner_predicates import ObservedFlow
import operand_proofs as proof
import execution_dimensions as dims
import execution_writes_paths as paths
from execution_dimensions import abi,check,read

REPORT = "5c3cc0f52fdd71f2afc3a60880f104d4b147cbcf6610de61139cd58645b801c1"
R = "AArch64_SystemAccessTrap"
T = "CheckTransactionalSystemAccess"
C = "AArch64_CheckSystemAccess"
B = "BranchTargetCheck"
FAULT = "AArch64_BranchTargetException"
BR = "AArch64_ExecutingBROrBLROrRetInstr"
BTI = "AArch64_ExecutingBTIInstr"
NAMES = (T,R,R+"Syndrome",C,B,FAULT,BR,BTI,"FailTransaction","FailTransaction__1",
         "ThisInstr","ThisInstrAddr","ExceptionSyndrome")


class Flow(ObservedFlow):
    def read(self,raw,n,path):
        if raw=='z__IMPDEF_boolean("")':
            return ("impdef",)
        if raw=="zUsingAArch32(UNIT)":
            return ("a32",)
        if raw=="zPSTATE.zBTYPE":
            return ("btype",)
        return super().read(raw,n,path)


def flatten(x):
    if x[0]=="and":
        return flatten(x[1])+flatten(x[2])
    return [x]


def cases(src,c):
    header = "function CheckTransactionalSystemAccess (op0, op1, crn, crm, op2, read) = {\n" \
             "    match ((((read @ op0) @ op1) @ crn) @ crm) @ op2 {\n"
    check(src.startswith(header) and src.endswith("\n    }\n}"),"transactional key")
    items = re.findall(r"^      ([^\n]+) => \{\n          return\((.*)\)\n      \},?$",src,re.M)
    check(len(items)==32 and src.count("=>")==32 and items[-1]==("_","false"),"case count")
    hi, = re.findall(r"^  __label__ (case_.+);$",c,re.M)
    *labels,finish,ret,error = hi.split(", ")
    check(len(labels)==32 and c.endswith(ret+": ;\n  return zcbz32402;\n"+error+
          ": ;\n\n  return false;\n}"),"case chain")
    arms = re.findall(r"^  \{\n    __label__ cleanup_.*?^  \}\n(case_\d+): ;",c,re.S|re.M)
    check(arms==labels,"unmatched case labels")
    prefix = c[:c.index("    __label__ cleanup_")]
    last = "zread"
    for (out,l,w,r),(size,name) in zip(
        re.findall(r"(\w+) = \((\w+) << (\d+)\) \| (\w+);",prefix),
        [(2,"zop0"),(3,"zop1"),(4,"zcrn"),(4,"zcrm"),(3,"zop2")],strict=True):
        check((l,int(w),r)==(last,size,name),"key order")
        last = out
    terms = []
    for (pattern,value),(cleanup,end,block,label) in zip(items,re.findall(
            r"^    __label__ (cleanup_\d+), (end_cleanup_\d+);\n(.*?)^  \}\n(case_\d+): ;",c,re.M|re.S),
            strict=True):
        tail = f"""    goto {cleanup};
    /* unreachable after return */
    goto {finish};
    goto {end};
  {cleanup}: ;
    goto {ret};
  {end}: ;
"""
        check(block.endswith(tail),"wrong cleanup transfer")
        part = block[:-len(tail)].replace(last,"zkey")
        guard = re.findall(r"if \(!\((z\w+)\)\) \{  goto (case_\d+);  \}",part)
        part = re.sub(r"if \(!\((z\w+)\)\) \{  goto case_\d+;  \}","GUARD;",part)
        q = Flow(part,{"zkey":17})
        if pattern!="_":
            (temp,dest), = guard
            check(dest==label,"case failure edge")
            actual = q.pred(temp,q.lines.index("GUARD;"))
            expected = paths.matches("key",pattern)
            check(flatten(paths.norm(actual))==flatten(expected),"mask "+str((actual,expected))[:197])
        else:
            check(not guard,"missing default")
        result, = re.findall(r"zcbz32402 = (\w+);",part)
        actual = q.pred(result,len(q.lines))
        expected = ("impdef",) if value=='__IMPDEF_boolean("")' else proof.freeze(json.loads(proof.observation("predicate",value)))
        check(actual==expected,"transaction reply "+str((actual,expected))[:192])
        terms.append((pattern,value))
    return terms


ACT = {"true":"yes","false":"no","PSTATE.EL == EL0":"el0",
       "PSTATE.EL == EL1 | PSTATE.EL == EL2 & HCR_EL2[E2H] == 0b1":"el1",
       "PSTATE.EL == EL2 & HCR_EL2[E2H] == 0b0":"el2","PSTATE.EL == EL3":"el3",
       '__IMPDEF_boolean("")':"implementation"}


def intervals(pattern):
    if pattern=="_":
        return []
    bits = paths.as_bits(pattern)
    check(len(bits)==17,"transaction key width")
    return [(17-m.end(),len(m[0]),int(m[0],2)) for m in re.finditer("[01]+",bits)]


def expected(table):
    answers = [None]*(1<<17)
    for pattern,reply in table:
        bits = "_"*17 if pattern=="_" else paths.as_bits(pattern)
        free = [i for i,k in enumerate(reversed(bits)) if k=="_"]
        base = int(bits.replace("_","0"),2)
        for j in range(1<<len(free)):
            key = base+sum(1<<i for bit,i in enumerate(free) if j>>bit&1)
            if answers[key] is None:
                answers[key] = ACT[reply]
    flags = bytes(x=="implementation" for x in answers)
    out = bytearray()
    for el in range(4):
        for host in [False,True]:
            bits = dict(yes=1,no=0,el0=el==0,el1=el==1 or el==2 and host,el2=el==2 and not host,
                        el3=el==3,implementation=2)
            out.extend(bits[x] for x in answers)
    return flags,bytes(out),Counter(answers)


DRIVER = r'''
#include <unistd.h>
#include <sys/wait.h>
extern struct zHCR_EL2_Type zHCR_EL2;
extern bool zCheckTransactionalSystemAccess(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static bool test(unsigned x) {
    return zCheckTransactionalSystemAccess((x>>14)&3,(x>>11)&7,(x>>7)&15,(x>>3)&15,x&7,x>>16);
}
static unsigned char skip_fault[1<<17];
int main(void) {
    if(fread(skip_fault,1,sizeof skip_fault,stdin)!=sizeof skip_fault) return 2;
    model_init();
    if(z__InitSystem(UNIT)!=UNIT || have_exception) return 3;
    int err[2];
    if(pipe(err)) return 4;
    pid_t child=fork();
    if(child<0) return 5;
    if(!child) {
        close(err[0]);
        if(dup2(err[1],STDERR_FILENO)<0 || !freopen("/dev/null","w",stdout)) _exit(6);
        close(err[1]);
        for(unsigned i=0;i<sizeof skip_fault;i++) if(skip_fault[i]) {
            (void)test(i);
            _exit(7);
        }
        _exit(8);
    }
    close(err[1]);
    int status;
    if(waitpid(child,&status,0)!=child || !WIFEXITED(status) || WEXITSTATUS(status)!=EXIT_FAILURE) return 9;
    char msg[512]={0};
    ssize_t n=read(err[0],msg,sizeof(msg)-1);
    close(err[0]);
    if(n<=0 || !strstr(msg,"Assertion failed: src/impdefs.sail:694.20-694.21")) return 10;
    for(unsigned el=0;el<4;el++) for(unsigned h=0;h<2;h++) {
        zPSTATE.zEL=el;
        zHCR_EL2.zbits=(uint64_t)h<<34;
        for(unsigned i=0;i<sizeof skip_fault;i++) {
            if(skip_fault[i]) continue;
            int result=test(i);
            if(have_exception || putchar(result)==EOF) return 11;
        }
    }
    return fflush(stdout)!=0;
}
'''


def trial(model,table):
    import inner_effects as ef
    driver = (ef.ABI+"\n"+ef.native.reset.abi(model)+DRIVER).encode()
    for name in ("struct zHCR_EL2_Type {uint64_t zbits;};","struct zHCR_EL2_Type zHCR_EL2;",
                 "bool zCheckTransactionalSystemAccess("+", ".join(["uint64_t"]*6)+");"):
        check(("\n"+name+"\n").encode() in model,"transaction ABI")
    flags,data,counts = expected(table)
    result = bytes(v for v in data if v!=2)
    return driver,flags,result,counts


def system_gate(s,c):
    check(s[C]=="""function AArch64_CheckSystemAccess (op0, op1, crn, crm, op2, rt, read) = {
    if HaveBTIExt() then {
        BranchTargetCheck()
    };
    if (HaveTME() & TSTATE.depth > 0) & not_bool(CheckTransactionalSystemAccess(op0, op1, crn, crm, op2, read)) then {
        FailTransaction(TMFailure_ERR, false)
    };
    return()
}""","other system check")
    abi.census.correspond(b"""unit zAArch64_CheckSystemAccess(uint64_t zop0,uint64_t zop1,uint64_t zcrn,
        uint64_t zcrm,uint64_t zop2,uint64_t zrt,uint64_t zread){
      __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
      unit zcbz31;
      {bool zgaz31;zgaz31=zHaveBTIExt(UNIT);unit zgsz31;
       if(zgaz31){{zgsz31=zBranchTargetCheck(UNIT);if(have_exception){goto end_block_exception_4;}}}
       else{zgsz31=UNIT;}}
      {bool zgaz36;{bool zgaz35;{bool zgaz32;zgaz32=zHaveTME(UNIT);
        bool zgsz32;if(zgaz32){
        RECREATE(sail_int)(&zghz31);COPY(sail_int)(&zghz31,zTSTATE.zdepth);
        {RECREATE(sail_int)(&zghz32);CONVERT_OF(sail_int,mach_int)(&zghz32,INT64_C(0));
         zgsz32=gt(zghz31,zghz32);}}else{zgsz32=false;}zgaz35=zgsz32;}
       bool zgsz33;if(zgaz35){bool zgaz33;
       zgaz33=zCheckTransactionalSystemAccess(zop0,zop1,zcrn,zcrm,zop2,zread);
       zgsz33=not(zgaz33);}else{zgsz33=false;}zgaz36=zgsz33;}
       unit zgsz34;if(zgaz36){{zgsz34=zFailTransaction(zTMFailure_ERR,false);
         if(have_exception){goto end_block_exception_4;}}}else{zgsz34=UNIT;}}
      zcbz31=UNIT;goto cleanup_1;goto end_cleanup_2;cleanup_1:;goto end_function_3;
      end_cleanup_2:;end_function_3:;return zcbz31;end_block_exception_4:;return UNIT;
    }""",c[C].encode())
    check("FailTransaction__1(cause, retry, false, Zeros(15))" in s["FailTransaction"] and
          "zFailTransaction__1(zcause, zretry, false, UINT64_C(0b000000000000000))" in c["FailTransaction"],
          "failure arguments")
    for raw,tokens in [(s["FailTransaction__1"],["TMFailure_ERR =>","result[19] = Bit(0b1)",
            "TSTATE.depth = 0","X_set(TSTATE.Rt, 64)","BranchTo(TSTATE.nPC, BranchType_TMFAIL",
            "EndOfInstruction()","return()"]),
            (c["FailTransaction__1"],["zTMFailure_ERR != zcause","INT64_C(19)","zX_set(",
             "zBranchTo(","zEndOfInstruction(UNIT)","if (have_exception)"])]:
        ordered(raw,tokens)


def ordered(raw,tokens):
    at = 0
    for t in tokens:
        at = raw.index(t,at)+len(t)


def branch(s,c):
    check("assert(HaveBTIExt() & not_bool(UsingAArch32()))" in s[B] and
          "if not_bool(branch_instr | bti_instr) then {\n        BTypeNext = 0b00" in s[B],
          "branch prerequisites")
    q = Flow(c[B],{})
    seen = []
    for n,l in enumerate(q.lines):
        if "sail_assert(" in l:
            name, = re.findall(r"sail_assert\((\w+),",l)
            check(q.pred(name,n)==("and",("state","zHaveBTIExt"),("not",("a32",))),"BTI assert")
            seen.append(1)
        if "zAArch64_BranchTargetException(" in l or "zBTypeNext =" in l:
            (x,m,side), = q.paths[n]
            v = paths.norm(q.pred(x,m))
            if "Exception" in l:
                check(side and v==("and",("and",("and",("id","zInGuardedPage"),
                      ("ne",("btype",),("lit","0b00"))),("not",("id","zBTypeCompatible"))),
                      ("not",("state","zHalted"))),"target trap "+str(v))
                seen.append(2)
            else:
                check(side and v==("not",("or",("id","zbranch_instr"),("id","zbti_instr"))) and
                      l=="zBTypeNext = UINT64_C(0b00);","branch update "+str(v))
                seen.append(3)
    check(seen==[1,2,3],"effect order")
    ordered(c[B],["zAArch64_BranchTargetException(","if (have_exception)",
                  "zbranch_instr = z"+BR+"(UNIT)","zbti_instr = z"+BTI+"(UNIT)","zBTypeNext ="])
    ordered(s[B],["((InGuardedPage & PSTATE.BTYPE != 0b00) & not_bool(BTypeCompatible)) & not_bool(Halted())",
                  FAULT+"(pc[51 .. 0])",BR+"()",BTI+"()","BTypeNext = 0b00"])
    for name,expected,bits in [(BR,[(7,25),(5,16),(4,21)],["1101011","11111"]),
                    (BTI,[(10,22),(10,12),(5,0),(4,8),(3,5)],["1101010100","0000110010","11111"])]:
        check([(int(a),int(b)) for a,b in re.findall(
            r"safe_rshift\(UINT64_MAX, 64 - (\d+)\) & \(zinstr >> INT64_C\((\d+)\)",c[name])]==expected,
            "branch fields")
        check([(int(a)-int(b)+1,int(b)) for a,b in re.findall(r"instr\[(\d+) \.\. (\d+)\]",s[name])]==expected,
              "source fields")
        ordered(s[name],["not_bool(HaveBTIExt())","ThisInstr()"]+["== 0b"+x for x in bits])
        ordered(c[name],["zHaveBTIExt(UNIT)","zThisInstr(UNIT)"]+["== UINT64_C(0b"+x+")" for x in bits])
    check("return(opc != 0b0101)" in s[BR] and "!= UINT64_C(0x5)" in c[BR] and
          "return(CRm == 0b0100 & [op2[0]] == 0b0)" in s[BTI] and "== UINT64_C(0x4)" in c[BTI] and
          re.search(r"UINT64_C\(1\) & \(zop2\w+ >> INT64_C\(0\)",c[BTI]),"wrong branch class")
    ordered(s[FAULT],["ExceptionSyndrome(Exception_BranchTarget)","[1 .. 0] = PSTATE.BTYPE",
        "[24 .. 2] = Zeros(23)","= EL1;","UInt(PSTATE.EL) > UInt(EL1)","target_el = PSTATE.EL",
        "(PSTATE.EL == EL0 & EL2Enabled()) & HCR_EL2[TGE] == 0b1","target_el = EL2",
        "AArch64_TakeException(target_el, except, preferred_exception_return, vect_offset)"])
    ordered(c[FAULT],["zThisInstrAddr(","zExceptionSyndrome(zException_BranchTarget)","zPSTATE.zBTYPE",
        "INT64_C(1)","INT64_C(0)","INT64_C(24)","INT64_C(2)","ztarget_el = zEL1",
        " > ","ztarget_el = zPSTATE.zEL"," == zEL0","zEL2Enabled(UNIT)","z_get_HCR_EL2_Type_TGE",
        "== UINT64_C(0b1)","ztarget_el = zEL2","zAArch64_TakeException(ztarget_el,",
        "zpreferred_exception_return","if (have_exception)"])


def trap(s,c):
    ordered(s[R],["assert((HaveEL(target_el) & target_el != EL0) & UInt(target_el) >= UInt(PSTATE.EL))",
        "ThisInstrAddr(64)","UInt(0x0)",R+"Syndrome(ThisInstr(), ec)",
        "AArch64_TakeException(target_el, except, preferred_exception_return, vect_offset)"])
    ordered(c[R],["zHaveEL(ztarget_el)","ztarget_el != zEL0",", ztarget_el, UINT64_C(2)",
        "sail_unsigned(","zPSTATE.zEL","sail_unsigned("," >= ","sail_assert(","INT64_C(64)",
        "zThisInstrAddr(","zvect_offset = INT64_C(0)","zThisInstr(UNIT)",
        "zAArch64_SystemAccessTrapSyndrome(zgaz318312, zec)",
        "zAArch64_TakeException(ztarget_el, zghz317574, zpreferred_exception_return, zghz317575)",
        "if (have_exception)"])
    check("return(__ThisInstr)" in s["ThisInstr"] and " = z__ThisInstr;" in c["ThisInstr"] and
          "r.syndrome = Zeros(25)" in s["ExceptionSyndrome"],"base syndrome")
    name = R+"Syndrome"
    src = s[name].split("24 => {",1)[1].split("},",1)[0]
    check("ExceptionSyndrome(Exception_SystemRegisterTrap)" in src and
          "except.syndrome[0] = Bit([instr[21]])" in src,"syndrome source")
    fields = [(int(a),int(b),int(y),int(z)) for a,b,y,z in re.findall(
        r"except.syndrome\[(\d+) \.\. (\d+)\] = instr\[(\d+) \.\. (\d+)\]",src)]
    check(fields==[(21,20,20,19),(19,17,7,5),(16,14,18,16),(13,10,15,12),
                   (9,5,4,0),(4,1,11,8)],"syndrome layout")
    raw = c[name]
    start = raw.index("INT64_C(24));\n        zgsz315742")
    body = raw[start:raw.index("goto finish_match_",start)]
    ordered(body,["eq_int(zghz317495, zghz317529)","if (!(zgsz315742))",
                  "zExceptionSyndrome(zException_SystemRegisterTrap)","zThisInstr(UNIT)"])
    parts = re.split(r"zghz317490.zsyndrome = z\w+;",body)
    check(len(parts)==8,"missing bitfield write")
    for (hi,lo,a,b),part in zip(fields,parts[:6],strict=True):
        width = hi-lo+1
        check(a-b+1==width,"different slice width")
        ordered(part,[" = zghz317490.zsyndrome;",f"safe_rshift(UINT64_MAX, 64 - {width}) & "
            f"(zinstrshadowz3390 >> INT64_C({b}))","UINT64_C(25)",f"INT64_C({hi})",f"INT64_C({lo})",
            f"UINT64_C({width})","vector_update_subrange_lbits(","CONVERT_OF(fbits, lbits)"])
    ordered(parts[6],[" = zghz317490.zsyndrome;","UINT64_C(1) & (zinstrshadowz3390 >> INT64_C(21))",
                      "update_fbits(","zBit(","UINT64_C(25)","INT64_C(0)","update_lbits("])


def empty_key(text,body,wrapper):
    s = fb.sail_function("ImpDefBool",text)
    keys = re.findall(r'if x == "([^"]+)" then',s)
    check('if x == ""' not in s and len(keys)==s.count(" then {") and "assert(false)" in s and
          "zImpDefBool(zx)" in wrapper,"empty implementation key")
    prefix = body[:body.index('concat_str(')]
    tests = re.findall(r'(\w+) = eq_string\(zx, "([^"]*)"\);\s+if \((\w+)\) goto then_\d+;',prefix)
    check([key for lhs,key,rhs in tests if lhs==rhs]==keys and
          'sail_assert(false, "src/impdefs.sail:694.20-694.21")' in body,"changed string cases")
    return len(keys)


def module(table):
    lines = ["import InnerSystem","import RequestRows","namespace NiuePay.InnerSystem",
             "open InnerRequests InnerPaths","set_option autoImplicit false",
             "set_option maxRecDepth 8192"]
    rules = []
    for p,v in table:
        tests = [f"(⟨{i},{w},by decide,by decide⟩,{n})" for i,w,n in intervals(p)]
        rules.append("⟨["+",".join(tests)+"],."+ACT[v]+"⟩")
    lines.append("def rules : List Rule := [\n  "+",\n  ".join(rules)+"]")
    lines.append("""
def access (s : Site) :=
  s.name == "AArch64_CheckSystemAccess" || s.name == "AArch64_SystemAccessTrap"

def shaped (s : Site) : Bool :=
  if s.name == "AArch64_CheckSystemAccess" then s.arguments.length == 7
  else s.name == "AArch64_SystemAccessTrap" &&
    match s.arguments with
    | [_,.num i] => i == 24
    | _ => false

theorem inventory : (sites.filter access).length = 10 ∧
    (sites.filter access).all shaped = true := by decide +kernel

theorem total {σ : Type} (m : Machine σ) (u : Store σ) (s : State)
    (site : Site) (mem : site ∈ sites.filter access) :
    ∃ t, ∀ c, transfer rules s c (request m u site c) = some t := by
  have ok := List.all_eq_true.mp inventory.2 site mem
  suffices h : ∃ t, transfer rules s false (request m u site false) = some t by
    obtain ⟨t,q⟩ := h
    exact ⟨t,fun c => by cases c <;> simp [equal,paired,q]⟩
  unfold shaped at ok
  split at ok
  · rename_i eq
    have size : site.arguments.length = 7 := by simpa using ok
    have len : (request m u site false).arguments.length = 7 := by simp [request,size]
    have name : (request m u site false).name = "AArch64_CheckSystemAccess" := eq_of_beq eq
    generalize request m u site false = r at *
    obtain ⟨d,n,i,xs⟩ := r
    simp only at len name
    subst n
    iterate 7
      obtain _|⟨_,xs⟩ := xs
      · simp at len
      simp at len
    subst xs
    exact ⟨_,rfl⟩
  · rw [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨name,shape⟩ := ok
    split at shape
    · rename_i a i arg
      have val : i = 24 := eq_of_beq shape
      subst i
      simp [request,transfer,name,arg,ExecutionWrites.eval]
    · contradiction

#print axioms inventory
#print axioms total
end NiuePay.InnerSystem
""")
    return "\n".join(lines)



IMPORTS = "import SystemRows\nopen NiuePay.InnerSystem"
FALSE = ["rules.length = 31","systemISS false 0 = 1","preserve true 0 = true",
         "scan 0 rules = Reply.yes"]


def inspect(s,c):
    check('"src/v8_base.sail:10588.50-10588.51"' in c[B] and
          '"src/v8_base.sail:33914.86-33914.87"' in c[R],"system assertion spans")
    table = cases(s[T],c[T])
    system_gate(s,c)
    branch(s,c)
    trap(s,c)
    ordered(s["ThisInstrAddr"],["assert(N == 64","return(_PC[N - 1 .. 0])"])
    ordered(c["ThisInstrAddr"],["INT64_C(64)","eq_int(","sail_assert(","INT64_C(1)",
            "sub_int(","z_PC, UINT64_C(64)","INT64_C(0)","vector_subrange_lbits("])
    return table


def mutations(s,c):
    edits = []
    for lang,k,x,y in [
        (c,T,"<< 2) | zop0","<< 2) | zop1"),
        (c,T,"goto case_11915;","goto case_11914;"),
        (s,T,"return(true)","return(false)"),
        (s,T,'__IMPDEF_boolean("")',"true"),
        (s,C,"TSTATE.depth > 0","TSTATE.depth >= 0"),
        (c,C,"zcrm, zop2, zread","zcrn, zop2, zread"),
        (s,B,"BTypeNext = 0b00","BTypeNext = 0b01"),
        (c,B,"zBTypeNext = UINT64_C(0b00)","zBTypeNext = UINT64_C(0b01)"),
        (s,BTI,"op2[0]","op2[1]"),
        (s,FAULT,"target_el = EL2","target_el = EL1"),
        (c,BR,"!= UINT64_C(0x5)","== UINT64_C(0x5)"),
        (s,R,"target_el != EL0","target_el != EL1"),
        (s,R+"Syndrome","[21 .. 20]","[22 .. 21]"),
        (c,R,"zvect_offset = INT64_C(0)","zvect_offset = INT64_C(1)"),
        (s,"FailTransaction__1","result[19]","result[18]"),
    ]:
        check(x in lang[k],"unused edit "+x)
        a,b = dict(s),dict(c)
        dst = a if lang is s else b
        dst[k] = dst[k].replace(x,y)
        try:
            inspect(a,b)
        except ValueError:
            edits.append(["Sail" if lang is s else "C",k,x,y])
        else:
            raise ValueError("accepted "+k+" "+x)
    return edits


def main():
    import inner_effects as ef
    p = proof.parser(__doc__)
    for name in ("operands","requests","object","gmp"):
        p.add_argument("--"+name,type=Path,required=name in ("operands","requests"))
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    _,requests = dims.pinned(a.requests,proof.STAGES["requests"]["report"])
    tree = a.packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(tree/k,12<<20,h).decode()
                     for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"])
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    s = {k:fb.sail_function(k,text) for k in NAMES}
    c = {k:model[spans["z"+k]].decode() for k in NAMES}
    keys = empty_key(text,model[spans["zImpDefBool"]].decode(),
                     model[spans["z__IMPDEF_boolean"]].decode())
    table = inspect(s,c)
    edits = mutations(s,c)
    driver,flags,result,counts = trial(model,table)
    if a.archive:
        exe = json.loads(read(a.archive/"report.json",1<<20,REPORT))["executable"]
        raw = read(a.archive/"observed.bin",2<<20)
    else:
        check(a.object and a.gmp,"supply --object and --gmp")
        raw,exe = ef.native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,flags)
    check(raw==result and len(raw)==1015808,"native permission outcomes")
    files = {k[:-5]:bs.decode() for k,bs in requests.items() if k.endswith(".lean")}
    files.update(InnerSystem=(proof.HERE/"InnerSystem.lean").read_text(),SystemRows=module(table))
    report = dict(requests=proof.STAGES["requests"]["report"],model=abi.dec.MODEL,object=ef.native.OBJECT,
                  executable=exe,controls=edits,strings=keys,classes=counts,native=len(raw),
                  bodies=[{k:proof.digest(v.encode()) for k,v in body.items()} for body in (s,c)])
    print(counts,keys,len(edits),len(raw),exe,flush=True)
    proof.seal(a,REPORT,files,dict(rules=table),report,IMPORTS,FALSE,
               blobs={"driver.c":driver,"observed.bin":raw,"skip.bin":flags})


if __name__=="__main__":
    main()
