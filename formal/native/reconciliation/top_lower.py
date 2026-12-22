"""Execute the forward Sail/C wrapper graphs into finite open decision trees.

Only local computation is executed here. Calls, mutable reads, writes,
exceptions, conditional edges and stop events remain in the tree. An index
in an answer term names a particular completed call, local to one activation.
"""
from dataclasses import dataclass, field
from copy import copy
import re

from decode_syntax import require
from top_reader import PAIR, PROCS


E, W, U, B = "enum z__InstrEnc", "uint64_t", "unit", "bool"
I, M, P = "sail_int", "int64_t", "lbits*"
D, R, Q = "struct zAccessDescriptor", "struct zInterruptReq", "struct zEDSCR_Type"
ABI = {name: (U, (U,)) for name in (
    "step_model __TopLevel __CycleEnd __InstructionExecute CheckPendingOSUnlockCatch "
    "CheckPendingResetCatch CheckResetCatch AArch64_CheckPCAlignment AArch32_CheckPCAlignment "
    "AArch64_CheckIllegalState AArch32_CheckIllegalState CheckSoftwareStep SPEPreExecution "
    "SPEPostExecution SPECycle __UpdateSystemCounter __EndCycle AArch32_PMUCycle AArch64_PMUCycle "
    "AArch64_UndefinedFault Unreachable AArch32_ITAdvance SSAdvance").split()}
for names, result, args in (
    ("__TryDecodeExecute __DecodeExecute __CheckForEmulatorTermination", U, (E,W)),
    ("__DefaultCond", W, (E,)),
    ("__SetThisInstrDetails", U, (E,W,W)),
    ("__FetchInstr", "struct "+PAIR, (W,)),
    ("ExecuteA64 ExecuteA32 ExecuteT16 ExecuteT32__1 PMUEvent UnallocatedA32_Instruction "
     "UnallocatedT32_16_Instruction UnallocatedT32_32_Instruction", U, (W,)),
    ("__DecodeA64 __DecodeA32 __DecodeT16 __DecodeT32", U, (I,W)),
    ("Halted UsingAArch32 AArch64_ExecutingERETInstr", B, (U,)),
    ("EDSCR_read", Q, (U,)), ("EDSCR_write", U, (Q,)),
    ("ThisInstrAddr", "void", (P,I)),
    ("TakePendingInterrupts", B, (R,)),
    ("CreateAccDescIFetch", D, (U,)),
    ("SetBTypeCompatible CheckPendingExceptionCatch AArch32_TakePhysicalSErrorException "
     "AArch64_TakePhysicalSErrorException", U, (B,)),
    ("AArch64_MemSingle_read AArch32_MemSingle_read", "void", (P,W,M,D,B)),
):
    for method in names.split():
        require(method not in ABI, "duplicate ABI")
        ABI[method] = result, args

# Operations with no Sail exception result. Stop and outside outcomes still
# interrupt their continuations. Their names and modes remain in the tree.
TOTAL = set("""
    __DefaultCond __SetThisInstrDetails __CheckForEmulatorTermination
    Halted UsingAArch32 EDSCR_read EDSCR_write ThisInstrAddr AArch64_ExecutingERETInstr
    CreateAccDescIFetch SetBTypeCompatible PMUEvent SPEPreExecution SPECycle
    __UpdateSystemCounter __EndCycle Unreachable AArch32_ITAdvance SSAdvance
""".split())

REG = {
    "PSTATE.nRW":"nrw", "PSTATE.IT":"it", "PSTATE.T":"thumb", "PSTATE.BTYPE":"btype",
    "__ThisInstrEnc":"enc", "__ThisInstr":"opcode", "__currentCond":"cond",
    "ShouldAdvanceIT":"advanceIT", "ShouldAdvanceSS":"advanceSS",
    "__BranchTaken":"taken", "__ExclusiveMonitorSet":"exclusive",
    "Branchtypetaken":"branch", "_PC":"pc", "InGuardedPage":"guarded",
    "BTypeNext":"btypeNext", "EDESR.bits":"edesr",
}
FIELDS = ("iesb_req","take_FIQ","take_IRQ","take_SE","take_vFIQ","take_vIRQ","take_vSE")
ENC = {"__A64":0,"__A32":1,"__T16":2,"__T32":3}
PREDICATES = {"IsSEE":"See", "IsUNDEFINED":"Undefined",
              "IsUNPREDICTABLE":"Unpredictable", "IsExceptionTaken":"ExceptionTaken"}
ERRORS = {tag:i for i,tag in enumerate([*PREDICATES.values(), "SError"])}
CONST = {**ENC, "BranchType_RESET":9, "BranchType_UNKNOWN":10,
         "PMU_EVENT_INST_SPEC":27, "PMU_EVENT_INST_RETIRED":8}
REG_C = {"z"+k.replace(".", ".z"):v for k,v in REG.items()}


def lit(n):
    return "lit", n


Z, Y = lit(0), lit(1)
THROW = ("raise",)
UNSET = ("unset",)
EXN = ("currentException",)
RESET = ("minusOne",)
NULL = ("unit",)


def is_value(x):
    return x[0] in ("lit","reg","arg","answer","tag","payload","eq","lt",
                    "cat","slice","add32","pipe","not","or","and","advanceC")


def branch(x, yes, no):
    if x[0] == "not":
        return branch(x[1], no, yes)
    if x[0] == "lit":
        require(x in (Z,Y), "predicate is not boolean")
        return yes if x == Y else no
    if x[0] == "or":
        return branch(x[1], yes, branch(x[2], yes, no))
    if x[0] == "and":
        return branch(x[1], branch(x[2], yes, no), no)
    require(is_value(x), "invalid branch "+str(x))
    return "test", x, yes, no


def eq(x,y):
    # Generated enum case comparisons put the enum constant first.
    if x[0] == y[0] == "lit":
        return lit(int(x == y))
    if x[0] == "lit":
        x, y = y, x
    return "eq", x,y


def cut(x,width,shift):
    if x[0] == "lit":
        return lit((x[1] >> shift) % (1 << width))
    if width == 64 and shift == 0:
        require(x[0] == "advanceC", "unexpected full-width slice")
        return x
    return "slice", width, shift, x


def add32(x,y):
    require(x[0:3] == ("slice",32,0) and y == lit(2), "second halfword address")
    return "add32", x, y


def constant(x):
    require(x[0] == "lit", "constant required "+str(x))
    return x[1]


def dynamic(x):
    return (x[0] == "reg" or
            any(dynamic(t) for t in x[1:] if isinstance(t, tuple)))


@dataclass
class State:
    env: dict = field(default_factory=dict)
    types: dict = field(default_factory=dict)
    stamps: dict = field(default_factory=dict)
    pending: bool = False
    exception: bool = False
    count: int = 0
    epoch: int = 0
    printed: bool = False

    def fork(self):
        branch_state = copy(self)
        branch_state.env = self.env.copy()
        branch_state.types = self.types.copy()
        branch_state.stamps = self.stamps.copy()
        return branch_state

    def store(self, key, val):
        self.env[key] = val
        if dynamic(val):
            self.stamps[key] = self.epoch
        else:
            self.stamps.pop(key, None)

    def read(self, key):
        require(self.stamps.get(key, self.epoch) == self.epoch, "stale dynamic read "+key)
        value = self.env[key]
        require(value != UNSET, "uninitialized read "+key)
        return value


class Lower:
    def __init__(self, fun):
        self.fn, self.c, self.code = fun.name, fun.c, fun.instructions
        self.reg = REG_C if self.c else REG
        self.constants = {("z" if self.c else "")+k:lit(n) for k,n in CONST.items()}
        self.constants.update({("Kind_z" if self.c else "")+"Error_"+tag:lit(n)
                               for tag,n in ERRORS.items()})
        self.constants.update({"true":Y, "false":Z, "UNIT":NULL, "minusOne":RESET})
        self.start = fun.entry
        self.params = fun.parameters
        self.visited = set()

    def run(self):
        s = State()
        abi_args = tuple(ty for ty in ABI[self.fn][1] if ty != U)
        require(len(abi_args) == len(self.params), "arity "+self.fn)
        for i, (param, ty) in enumerate(zip(self.params,abi_args)):
            s.types[param] = ty
            s.store(param, ("arg",i))
        return self.exec(s,self.start)

    def var(self,s,key):
        if key in s.env and s.types.get(key) != "struct:zInterruptReq":
            return s.read(key)
        if key in self.constants:
            return self.constants[key]
        if key in self.reg:
            return "reg", self.reg[key]
        if key == "have_exception" and self.c:
            return lit(int(s.pending))
        if key in ("currentException","exceptionTag","exceptionPayload"):
            require(s.exception, "exception value unavailable")
            return {"currentException":EXN, "exceptionTag":("tag",),
                    "exceptionPayload":("payload",)}[key]
        if key in ("magicValue","opcodePresent"):
            return "reg", "magic" if key=="magicValue" else "present"
        if key == "z__emulator_termination_opcode.kind":
            return ("option",)
        if key == "Kind_zSomezIbzK":
            return ("some",)
        if key in ("UINT64_MAX","throw_location"):
            return key,
        if "." in key:
            stem,part = key.split(".")
            if part in ("ztup0","ztup1") and stem in s.env:
                pair = s.read(stem)
                require(pair[0] == "pair", "tuple access")
                return pair[1 if part == "ztup0" else 2]
        if s.types.get(key) == "struct:zInterruptReq" or key == "interrupt_req":
            return ("request", *(s.read(key+(".z" if self.c else ".")+f) for f in FIELDS))
        raise ValueError("unbound name "+key)

    def pure(self,s,x):
        tag = x[0]
        if tag == "var":
            return self.var(s,x[1])
        if tag == "lit":
            return lit(int(x[1],0))
        if tag == "ref":
            return x
        if tag == "string":
            return x
        if tag == "call":
            args = tuple(self.pure(s,a) for a in x[2])
            return self.primitive(s,x[1],args)
        if tag == "not":
            return "not", self.pure(s,x[1])
        if tag == "slice":
            hi,lo = (constant(self.pure(s,a)) for a in x[2:])
            require(0 <= lo <= hi < 64, "slice bounds")
            return cut(self.pure(s,x[1]), hi-lo+1,lo)
        a,b = (self.pure(s,v) for v in x[1:])
        if tag == "pair":
            return tag,a,b
        if tag in ("==","!="):
            if (a,b) == (("option",),("some",)):
                val = ("reg","present")
            else:
                require(is_value(a) and is_value(b), "unsupported equality")
                val = eq(a,b)
            return ("not",val) if tag == "!=" else val
        if tag == "<":
            return "lt",a,b
        if tag == "-":
            return lit(constant(a)-constant(b))
        if tag == "+" and not self.c:
            return add32(a,b)
        if tag in ("|","&") and not self.c:
            return ("or" if tag=="|" else "and"),a,b
        if tag == "@":
            return "cat",a,b
        if self.c:
            if tag == "<<":
                require(b == lit(16), "C concat width")
                return "shift",a
            if tag == "|":
                require(a[0] == "shift", "C concatenation")
                return "cat",a[1],b
            if tag == ">>":
                return "right",a,constant(b)
            if tag == "&":
                require(a[0] == "mask" and b[0] == "right", "masked slice")
                require(0 < a[1] <= 64 and 0 <= b[2] < 64, "invalid C slice")
                return cut(b[1],a[1],b[2])
        raise ValueError("unsupported expression "+str(x))

    def primitive(self,s,name,args):
        f = name.removeprefix("z") if self.c else name
        if f in PREDICATES:
            require(args == (EXN,), "wrong exception predicate")
            return eq(("tag",),lit(ERRORS[PREDICATES[f]]))
        if f == ("not" if self.c else "not_bool"):
            a, = args
            return "not",a
        if f == "IsZero":
            a, = args
            if self.c:
                require(a[:2] == ("bits",32), "IsZero width")
                a = a[2]
            return eq(a,Z)
        if f == ("_update_EDSCR_Type_PipeAdv" if self.c else "withPipe"):
            a,b = args
            require(b == Y, "unexpected pipe flag")
            return "pipe",a
        if not self.c:
            if f == "PC_read":
                require(not args,"PC getter")
                return "reg","pc"
            if f == "UInt":
                a, = args
                return a
            if f == "Zeros":
                require(args in ((lit(16),),(lit(4),)), "zero width")
                return Z
            if f == "__DefaultCond" and args == (Z,):
                # The closed A64 arm is also reduced from the extracted body in Lean.
                return lit(14)
        if self.c:
            if name in ("UINT64_C","INT64_C"):
                a, = args
                require(a[0] == "lit" or (name == "INT64_C" and a == RESET), "integer literal")
                return a
            if name in ("eq_zBranchType","eq_z__InstrEnc"):
                return eq(*args)
            if name == "safe_rshift":
                a,n = args
                require(a == ("UINT64_MAX",), "slice mask")
                return "mask",64-constant(n)
            if name == "CONVERT_OF:fbits:lbits":
                a,b = args
                require(b == Y,"bit order")
                require(a[0] == "bits" or a == ("reg","magic"),"bit conversion")
                return a[2] if a[0] == "bits" else a
            if name == "CONVERT_OF:mach_int:sail_int":
                a, = args
                require(a[:3] == ("slice",5,11), "unexpected narrowing")
                return a
            if name == "zundefined___InstrEnc":
                require(args == (NULL,), "undefined encoding")
                return Z
        raise ValueError("unknown primitive "+str((name,args)))


    def invoke(self,s,name,args,cont,thrown):
        result,kinds = ABI[name]
        output = None
        if self.c and result == "void":
            pointer,*args = args
            require(pointer[0] == "ref" and kinds[0] == P, "missing lbits output")
            output = pointer[1]
            require(s.types.get(output) == "lbits", "unprepared result "+output)
        if self.c and kinds == (U,):
            require(args == (NULL,), "expected unit "+name)
            args = ()
        require(len(args) == sum(k not in (P,U) for k in kinds), "arity "+name)
        if name == "TakePendingInterrupts":
            req, = args
            require(req[0] == "request" and len(req) == len(FIELDS)+1,"interrupt request")
            args = req[1:]
        require(all(is_value(a) for a in args), "bad arguments "+str((name,args)))
        idx = s.count
        normal = s.fork()
        normal.count += 1
        normal.epoch += 1
        val = ("answer",idx,0)
        if result == U:
            val = NULL
        if name == "__FetchInstr":
            val = ("pair",val,("answer",idx,1))
        if output:
            size = constant(args[0]) if name=="ThisInstrAddr" else 8*constant(args[1])
            require(size in (16,32,64), "read width")
            normal.store(output,("bits",size,val))
            val = NULL
        good = cont(normal,val)
        if name in TOTAL:
            bad = ("outside", "total")
        else:
            error = s.fork()
            error.exception = True
            error.epoch += 1
            error.pending = self.c
            # A throwing C call assigns the dummy ABI return first. Do not
            # expose a register result from a failed source call.
            if self.c:
                if name == "__FetchInstr":
                    dummy = ("pair",lit(1),lit(0xdeadc0de))
                else:
                    dummy = NULL if result in (U,"void") else UNSET
                bad = cont(error,dummy)
            else:
                bad = self.exec(error,thrown)
        return "call",name,tuple(args),good,bad

    def bind(self,s,x,cont,thrown):
        if x[0] != "call":
            return cont(s,self.pure(s,x))
        raw = x[1]
        name = raw.removeprefix("z") if self.c else raw
        if not self.c and raw == "not_bool" and x[2] == (("call","AArch64_ExecutingERETInstr",()),):
            return self.bind(s,x[2][0],lambda t,v:cont(t,("not",v)),thrown)
        if not self.c and raw == "EDSCR_write":
            (setter,) = x[2]
            require(setter == ("call","withPipe", (("call","EDSCR_read",()),("lit","1"))),
                    "EDSCR update")
            return self.invoke(s,"EDSCR_read",(),lambda t,v:self.invoke(
                t,raw,(("pipe",v),),cont,thrown),thrown)
        if not self.c and raw == "__SetThisInstrDetails":
            a,b,c = x[2]
            require(c[0:2] == ("call","__DefaultCond"), "default condition")
            cond, = c[2]
            if self.pure(s,cond) != Z:
                return self.bind(s,c,lambda t,v:self.invoke(
                    t,raw,(self.pure(t,a),self.pure(t,b),v),cont,thrown),thrown)
        args = tuple(self.pure(s,a) for a in x[2])
        if name in ABI:
            require(not self.c or raw == "z"+name, "unbound C callee")
            return self.invoke(s,name,args,cont,thrown)
        if self.c and raw.startswith("sail_match_failure"):
            require(raw == "sail_match_failure" and self.fn == "__CheckForEmulatorTermination"
                    and args == (("string",'"__CheckForEmulatorTermination"'),) and s.printed,
                    "unexpected match failure")
            return ("stop",)
        return cont(s,self.primitive(s,raw,args))

    def runtime(self,s,x,k):
        name = x[1]
        args = tuple(self.pure(s,a) for a in x[2])
        if name == "COPY:sail_string":
            require(s.pending and args[0] == ("throw_location",)
                    and len(args)==2 and args[1][0]=="string", "throw metadata")
            return self.exec(s,k)
        require(args[0][0] == "ref", "runtime pointer "+name)
        key = args[0][1]
        rest = args[1:]
        if name.startswith("RECREATE:"):
            ty = name.split(":")[1]
            require(not rest and ty in ("lbits","sail_int") and re.fullmatch("zghz3[0-9]+",key),
                    "scratch reset")
            s.types[key] = ty
            s.store(key,UNSET)
            return self.exec(s,k)
        if name.startswith(("CREATE:","KILL:")):
            ty = name.split(":")[1]
            require(not rest and ty in ("zexception","sail_string")
                    and s.types.get(key)==("struct:zexception" if ty=="zexception" else ty),
                    "runtime object type")
            s.store(key,UNSET)
            return self.exec(s,k)
        if name == "CONVERT_OF:sail_int:mach_int" and key=="zSEE":
            require(rest == (RESET,), "SEE initialization")
            s.epoch += 1
            return "reset",self.exec(s,k)
        require(key in s.types, "undeclared output "+key)
        if name == "COPY:zexception":
            require(s.types[key] == "struct:zexception" and rest == (EXN,), "caught exception")
            value = EXN
        elif name == "CONVERT_OF:lbits:fbits":
            bits,n,order = rest
            require(s.types[key]=="lbits" and order==Y, "bit order")
            width = constant(n)
            if bits[0] == "slice":
                require(width==bits[1], "slice conversion")
            else:
                require(bits in (("reg","pc"),("reg","magic"),("reg","edesr"))
                        and width==(64 if bits==("reg","pc") else 32), "wrong bit width")
            value = ("bits",width,bits)
        elif name == "CONVERT_OF:sail_int:mach_int":
            value, = rest
            require(s.types[key]==I and value[0]=="lit", "integer output")
        elif name == "sail_unsigned":
            bits, = rest
            require(s.types[key]==I and bits[0]=="bits" and bits[1] in (5,64),"unsigned input")
            value = bits[2]
        elif name == "add_bits_int":
            bits,n = rest
            require(s.types[key]=="lbits" and bits[0]=="bits", "addition ABI")
            if bits[1] == 64:
                require(bits[2]==("reg","pc") and n in (lit(2),lit(4)), "fixed PC increment")
                value = ("bits",64,("advanceC",n))
            else:
                require(bits[1]==32,"second half width")
                value = ("bits",32,add32(bits[2],n))
        elif name == "string_of_lbits":
            bits, = rest
            require(bits == ("bits",32,("reg","magic")), "termination opcode text")
            value = ("formatted",bits[2])
        elif name == "concat_str":
            a,b = rest
            value = ("concat",a,b)
        else:
            raise ValueError("unexpected runtime function "+name)
        s.store(key,value)
        return self.exec(s,k)

    def assign(self,s,key,v,k):
        if key in self.reg:
            reg = self.reg[key]
            s.epoch += 1
            if reg == "pc":
                require(self.c and v[0]=="advanceC", "PC advance")
                if v[1] == lit(2):
                    return "write",reg,("add64",("reg","pc"),v[1]),self.exec(s,k)
                return "advance",True,self.exec(s,k)
            if reg == "advanceIT" and v[0] == "and":
                return branch(v[1],("write",reg,v[2],self.exec(s.fork(),k)),
                              ("write",reg,Z,self.exec(s,k)))
            require(is_value(v), "register value")
            return "write",reg,v,self.exec(s,k)
        if not self.c and key=="SEE":
            require(v==RESET, "source SEE")
            s.epoch += 1
            return "reset",self.exec(s,k)
        if self.c and key == "have_exception":
            require(s.exception and v in (Y,Z), "invalid exception flag")
            s.pending = v==Y
        elif self.c and "." in key:
            stem,part = key.split(".")
            if part in ("ztup0","ztup1"):
                require(s.types.get(stem) == "struct:"+PAIR, "result pair")
                pair = s.env[stem]
                if part=="ztup0":
                    require(pair == UNSET,"tuple order")
                    s.store(stem,("pair",v,UNSET))
                else:
                    require(pair[0]=="pair","tuple order")
                    s.store(stem,("pair",pair[1],v))
            else:
                require(s.types.get(stem) == "struct:zInterruptReq"
                        and part in {"z"+field for field in FIELDS}, "C field "+key)
                s.store(key,v)
        else:
            if self.c:
                require(key in s.types, "undeclared binding "+key)
                if s.types[key]==U:
                    require(v in (NULL,Z), "nonunit write "+key)
            s.store(key,v)
        return self.exec(s,k)

    def exec(self,s,i):
        require(0<=i<len(self.code), "fallthrough "+self.fn)
        self.visited.add(i)
        op = self.code[i]
        tag = op[0]
        if tag == "jump":
            return self.exec(s,op[1])
        if tag == "declare":
            key = op[1]
            require(key not in s.types and key not in self.constants and key not in self.reg,
                    "shadowed C variable "+key)
            s.types[key] = op[2]
            s.store(key,UNSET)
            return self.exec(s,i+1)
        k,thrown = (i+1,None) if self.c or tag=="propagate" else op[-2:]
        if tag in ("branch","test"):
            yes,no = (i+1,op[2]) if self.c else (op[2],op[3])
            def select(t,val):
                if val in (Z,Y):
                    return self.exec(t,yes if val==Y else no)
                if val[0]=="not" and val[1] in (Y,Z):
                    return self.exec(t,no if val[1]==Y else yes)
                return branch(val,self.exec(t.fork(),yes),self.exec(t,no))
            return self.bind(s,op[1],select,thrown)
        if tag == "assign":
            key,x = op[1:3]
            if not self.c and x == ("var","undefined"):
                if key=="interrupt_req":
                    for field in FIELDS:
                        s.store("interrupt_req."+field,Z)
                    return self.exec(s,k)
                require(key in ("interrupt_taken","enc","instr","hw1","hw2","isT16","cond"),
                        "unknown undefined")
                return self.assign(s,key,Z,k)
            if self.c and x[0] == "var" and s.env.get(x[1]) == UNSET:
                require(self.fn == "__InstructionExecute" and s.pending
                        and s.types[x[1]] == s.types[key] == U,
                        "uninitialized C read "+key)
                return "discard",self.assign(s,key,NULL,k)
            if self.c and x[:2] == ("call","print"):
                value, = x[2]
                txt = self.pure(s,value)
                require(txt[0]=="concat" and txt[1][0]=="concat" and
                        txt[1][2]==("formatted",("reg","magic")), "termination message")
                self.print_shape(txt[1][1][1],txt[2][1])
                s.printed = True
                return self.assign(s,key,NULL,k)
            return self.bind(s,x,lambda t,v:self.assign(t,key,v,k),thrown)
        if tag == "tuple":
            require(not self.c and not op[3], "tuple binding")
            a,b = op[1]
            def receive(t,val):
                require(val[0]=="pair", "fetch result")
                t.store(a,val[1])
                t.store(b,val[2])
                return self.exec(t,k)
            return self.bind(s,op[2],receive,thrown)
        if tag == "eval":
            x = op[1]
            if self.c and x[0]=="call" and x[1].startswith((
                "CREATE:","RECREATE:","KILL:","COPY:","CONVERT_OF:",
                "sail_unsigned","add_bits_int","string_of_lbits","concat_str"
            )):
                return self.runtime(s,x,k)
            def discard(t,v):
                require(v in (Z,NULL),"discarding value")
                return self.exec(t,k)
            return self.bind(s,x,discard,thrown)
        if tag == "return":
            val = self.pure(s,op[1])
            if s.pending:
                require(s.exception,"missing exception")
                if self.fn=="__FetchInstr":
                    require(val==("pair",lit(1),lit(0xdeadc0de)), "fetch throw dummy")
                return THROW
            if ABI[self.fn][0]==U:
                require(val in (NULL,Z),"unit result")
                return "ret",Z,Z
            if self.fn == "__FetchInstr":
                require(val[0]=="pair" and all(is_value(x) for x in val[1:]),"fetch tuple")
                return "ret",val[1],val[2]
            require(is_value(val),"return value")
            return "ret", val,Z
        if tag == "propagate":
            require(s.exception,"no exception to propagate")
            return THROW
        if tag == "throw":
            require(s.read(op[1]) == EXN,"not rethrowing the caught exception")
            return self.exec(s,thrown)
        if tag == "unmatched":
            return "unmatched",self.exec(s,op[1])
        if tag == "advance":
            s.epoch += 1
            return "advance",False,self.exec(s,k)
        if tag == "print":
            require(self.pure(s,op[2]) == ("reg","magic"), "opcode print")
            self.print_shape(op[1],op[3])
            s.printed = True
            return self.exec(s,k)
        if tag == "exit":
            require(s.printed,"missing stop diagnostic")
            return ("stop",)
        raise ValueError("unknown instruction "+str(op))

    @staticmethod
    def print_shape(lead,tail):
        require(lead == '"[Sail] Terminating emulation at opcode "' and tail == '"\\n"',
                "diagnostic format")

