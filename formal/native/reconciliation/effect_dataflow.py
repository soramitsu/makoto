"""Translate structured Sail and generated control transfers to value and effect terms.

Terms here concern the mathematical value projection. The macro conversions
in a source of C values must meet their representation preconditions.
"""
import re

from effect_graph import walk, flow
from dispatch_formals import encode
from open_operands import check

PURE = set("""
DIV MOD UInt SInt Max Min Elem_read Elem_set ZeroExtend SignExtend Replicate
Zeros FPZero EOR not not_bool not_vec Bit ASR LSL LSR Abs __UNKNOWN_bits
""".split())

OP = {
    "zinteger_access":"at", "zfdiv_int":"DIV", "eq_zInstrSet":"==", "eq_zBranchType":"==",
    "zneq_anyzIEMOPSStagez5zK":"!=", "zneq_anyzIEMBReqDomainz5zK":"!=",
    "zneq_anyzIEMemOpz5zK":"!=", "zneq_anyzIESecurityStatez5zK":"!=",
    "zneq_anyzIEFPUnaryOpz5zK":"!=",
    **{"eq_z"+t:"==" for t in ("FPConvOp","CountOp","MoveWideOp","Constraint","MBReqDomain",
                                 "SecurityState","MOPSStage")},
    "zreverse_endianness":"BigEndianReverse",
    "eq_zMemOp":"==", "eq_sbits":"==", "zneq_bool":"!=", "bitvector_access":"at",
    "div_real":"wireDiv","to_real":"Real",
    "ediv_int":"DIV", "emod_int":"MOD", "zfmod_int":"MOD", "sail_signed":"SInt",
    "sail_unsigned":"UInt", "min_int":"Min", "max_int":"Max", "neg_int":"neg",
    "add_int":"+", "sub_int":"-", "mult_int":"*", "add_bits":"+", "sub_bits":"-",
    "add_sbits":"+", "sub_sbits":"-", "add_bits_int":"+", "sub_bits_int":"-",
    "shl_int":"<<", "shr_int":">>", "shr_mach_int":">>", "eq_int":"==",
    "lt":"<", "gt":">", "lteq":"<=", "gteq":">=", "eq_bool":"==",
    "vector_access_zz5vecz8z5bvz9":"at", "vector_update_zz5vecz8z5bvz9":"put",
    "vector_subrange_lbits":"slice", "zinteger_subrange":"slice",
    "UNDEFINED:lbits":"undef", "UNDEFINED:vector_zz5vecz8z5bvz9":"vector",
    "zAlign_bits":"Align", "wireNot":"wireNot", "safe_rshift":"safe_rshift", "replicate_bits":"Replicate", "append":"@",
    "arith_shiftr":"ASR", "shiftl":"LSL", "shiftr":"LSR", "abs_int":"Abs",
    "vector_update_subrange_lbits":"with","pow2":"pow2","update_lbits":"update",
    "z_shr_int_general":">>", "zneq_int":"!=", "xor_sbits":"EOR", "xor_bits":"EOR",
    "z_shl_int_general":"<<", "zero_extend":"ZeroExtend", "sign_extend":"SignExtend",
    "and_sbits":"&", "or_sbits":"|", "and_bits":"&", "or_bits":"|",
    "not":"not", "not_sbits":"not_vec", "not_bits":"not_vec",
    **{encode(k):k for k in PURE},
}


def assigned(block,c):
    for e in walk(block):
        if e[0]=="assign":
            yield e[1].split(".")[0] if e[1].endswith((".first",".zfirst")) else e[1]
        if not c and e[0]=="pairwrite":
            yield from ("x","y")
        if not c and e[0]=="tuple" and len(e)==4 and e[1] and e[1][0] not in (
                "var","lit","call","at","slice"):
            yield from e[1]
        if not c and e[0]=="replace":
            check(e[1][0] in ("at","slice") and e[1][1][0]=="var","nested assignment")
            yield e[1][1][1]
        if c and e[0]=="call" and e[2] and e[2][0][0]=="ref" and not e[1].startswith("KILL:"):
            yield e[2][0][1]


def term(op,*args):
    if op=="ite" and args[0] in ("false","true"):
        return args[1] if args[0]=="true" else args[2]
    if op=="__UNKNOWN_bits" and isinstance(args[0],int):
        return term("undef",*args)
    if op=="ZeroExtend" and isinstance(args[0],int) and isinstance(args[1],int):
        if 0<=args[0]<1<<min(64,max(0,args[1])):
            return args[0]
    if op=="undef" and args[0] in (128,256):
        return ("Zeros",args[0])
    if op=="&" and args[0]==1 and type(args[1])==tuple and args[1][0]==">>":
        v,i = args[1][1:]
        return ("slice",v,i,i)
    if op=="&" and type(args[0])==tuple and args[0][0]=="not_vec" and args[1]==1:
        return ("not_vec",args[0][1])
    if op=="FPZero" and args[0]==0 and args[1] in (16,32,64):
        return 0
    if op=="safe_rshift" and all(isinstance(x,int) for x in args) and 0<=args[1]<=64:
        return args[0]>>args[1]
    if op=="<<" and args==(1,64):
        return 1<<64
    if op=="slice" and args==(0,127,0):
        return ("Zeros",128)
    if op=="Bit" and args[0] in (0,1):
        return args[0]
    if op=="andThen" and type(args[0])==tuple and args[0][0]=="andThen":
        return term("andThen",args[0][1],term("andThen",args[0][2],args[1]))
    if op=="orElse" and type(args[0])==tuple and args[0][0]=="orElse":
        return term("orElse",args[0][1],term("orElse",args[0][2],args[1]))
    if op=="&" and isinstance(args[0],int) and type(args[1])==tuple and args[1][0]==">>":
        mask = args[0]
        if mask>0 and mask&(mask+1)==0 and isinstance(args[1][2],int):
            v,i = args[1][1:]
            return ("slice",v,i+mask.bit_length()-1,i)
    if op in ("Zeros","undef") and isinstance(args[0],int) and 0<args[0]<=64:
        return 0
    if op=="UInt" and isinstance(args[0],int) and args[0]>=0:
        return args[0]
    if op=="ite" and args[0] in ("false","true"):
        return args[1] if args[0]=="true" else args[2]
    if op=="__UNKNOWN_bits" and isinstance(args[0],int):
        return term("undef",*args)
    if op=="ZeroExtend" and args[0]==0:
        return 0
    if op=="ite" and args[1]==args[2]:
        return args[1]
    if op=="ite" and args[2]=="false" and args[1]!="true":
        return term("andThen",args[0],args[1])
    if op=="ite" and args[1]=="true" and args[2]!="false":
        return term("orElse",args[0],args[2])
    if op=="not_bool":
        op = "not"
    if op=="ite" and args[1:]==("true","false"):
        return args[0]
    if op=="ite" and args[1:]==("false","true"):
        return ("not",args[0])
    if op=="neg" and isinstance(args[0],int):
        return -args[0]
    if len(args)==2:
        a,b = args
        if isinstance(a,int) and isinstance(b,int):
            if op=="+": return a+b
            if op=="-": return a-b
            if op=="*": return a*b
            if op=="DIV" and b>0: return a//b
            if op=="MOD" and b>0: return a%b
        if op=="+" and a==0: return b
        if op=="+" and b==0: return a
        if op=="-" and b==0: return a
        if op=="*" and a==1: return b
        if op=="*" and b==1: return a
    return (op,*args)


class Projection:
    def __init__(self,sig,alphabet,stores):
        self.sig = sig
        self.events = alphabet
        self.stores = stores
        self.out = []
        self.env = {x[int(self.c)]:("arg",i) for i,x in enumerate(sig["parameters"])}
        self.frames = 0
        self.calls = 0
        self.casts = []
        self.wraps = []
        self.zero_width = {}
        self.replies = {}
        self.units = set()

    def read(self,key):
        if (key.startswith("zEL") if self.c else key.startswith("EL")) and key[-1] in "0123":
            check(re.fullmatch("z?EL[0-3]",key),"other enum")
            return key if self.c else encode(key)
        if key==("zLOG2_TAG_GRANULE" if self.c else "LOG2_TAG_GRANULE"):
            return 4
        if key==("zTAG_GRANULE" if self.c else "TAG_GRANULE"):
            return 16
        if key=="zFPSR.zbits":
            idx = self.calls
            self.calls += 1
            self.out.append(("read",idx,key))
            return ("reply",idx)
        if key.endswith(".bits") and self.c:
            return self.read(key[:-5])
        if not self.c and key.startswith("loop_") and ("index",self.frames-1)==self.env.get(key[5:]):
            return self.env[key[5:]]
        enum = key[1:] if self.c and key.startswith("z") else key if not self.c else ""
        if enum in ("AArch32_NonDebugState","AArch32_DebugState"):
            return encode(enum)
        if enum.startswith(("ReduceOp_","AccessType_","BranchType_","InstrSet_","SRType_","M32_","MemAtomicOp_","MemOp_","DebugHalt_","FPRounding_","SS_","WFxType_",
                            "FPUnaryOp_","FPConvOp_","CountOp_","MoveWideOp_","TMFailure_",
                            "MOPSStage_","MBReqDomain_","MBReqTypes_","SecurityState_","GCSInstType_", "Unpredictable_","Constraint_")):
            return encode(enum)
        if self.c and key.endswith(".zbits") and key[:-6] in self.env:
            return self.env[key[:-6]]
        bare = key.split(".")[0]
        if self.c:
            bare = bare.removeprefix("z")
        if re.fullmatch(r"FPSID|SCR|FPSR|RGSR_EL1|HCRX?_EL2|SCTLR_EL[123]|GCR_EL1|GMID_EL1|"
                        r"DCZID_EL0|ACCDATA_EL1|SCR_EL3|SPSR_[A-Za-z0-9_]+|ELR_EL[123]|"
                        r"DLR_EL0|DSPSR_EL0|LR_mon|ESR_EL[123]",bare):
            label = key if self.c else ".".join(map(encode,key.split(".")))
            idx = self.calls
            self.calls += 1
            self.out.append(("read",idx,label))
            return ("reply",idx)
        if key.split(".")[0] in (("zPSTATE","zTSTATE","zSPESampleInFlight","zInGuardedPage") if self.c
                                  else ("PSTATE","TSTATE","SPESampleInFlight","InGuardedPage")):
            loc = key if self.c else ".".join(map(encode,key.split(".")))
            idx = self.calls
            self.calls += 1
            self.replies[idx] = loc,()
            self.out.append(("read",idx,loc))
            return ("reply",idx)
        if key in (("zTMFailure_ERR","zFPRounding_ODD") if self.c else
                   ("TMFailure_ERR","FPRounding_ODD")):
            return key if self.c else encode(key)
        if self.c and key=="UINT64_MAX":
            return (1<<64)-1
        if key in ("true","false","UNIT"):
            return key
        for field in ("first","acctype"):
            if key.endswith((".z" if self.c else ".")+field):
                return (field,self.read(key.split(".")[0]))
        if key not in self.env and self.c and (m:=re.fullmatch(r"(\w+)\.ztup(\d+)",key)):
            return ("field",self.read(m[1]),int(m[2]))
        if key in (("zMemOp_LOAD","zMemOp_STORE") if self.c else ("MemOp_LOAD","MemOp_STORE")):
            return key if self.c else encode(key)
        if key not in self.env and key in self.units:
            return "UNIT"
        check(key in self.env,"free "+re.sub("[0-9]+$","",key))
        return self.env[key]

    def request(self,key,args):
        check(key in self.events,"unknown "+key)
        idx = self.calls
        self.calls += 1
        self.replies[idx] = key,args
        self.out.append(("call",idx,key,args))
        return ("reply",idx)

    def child(self,block):
        old_out,old_env = self.out,self.env
        self.out,self.env = [],self.env.copy()
        result = self.block(block)
        ops,env = tuple(self.out),self.env
        self.out,self.env = old_out,old_env
        return ops,env,result

    def branch(self,test,a,b):
        condition = self.expr(test)
        yes,l,x = self.child(a)
        no,r,y = self.child(b)
        if (len(yes)==len(no)==1 and yes[0][0]=="write" and yes[0][:2]==no[0][:2]):
            self.out.append(("write",yes[0][1],term("ite",condition,yes[0][2],no[0][2])))
        elif yes or no:
            self.out.append(("branch",condition,yes,no))
        for key in (l.keys() & r.keys()) | self.env.keys():
            if key not in l or key not in r:
                self.env.pop(key,None)
            elif key in self.env or self.c:
                self.env[key] = term("ite",condition,l[key],r[key])
        return term("ite",condition,x,y)

    def loop(self,var,lo,hi,inc,body):
        frame = self.frames
        self.frames += 1
        carried = (set(assigned(body,self.c)) & self.env.keys())-{var}
        names = sorted(carried,key=lambda k:(repr(self.env[k]),k))
        init = tuple(self.env[k] for k in names)

        previous = self.env
        self.env = self.env.copy()
        self.env[var] = ("index",frame)
        for i,k in enumerate(names):
            self.env[k] = ("carry",frame,i)
        ops,env,_ = self.child(body)
        check(self.env[var]==env[var],"counter write")
        end = tuple(env[k] for k in names)
        self.out.append(("loop",frame,lo,hi,inc,init,ops,end))
        self.env = previous
        for i,k in enumerate(names):
            self.env[k] = ("exit",frame,i)
        if self.c:
            self.env.pop(var,None)

    def bounded(self,guard,test,body):
        # MOPS has pure guards and no general bound on the size chosen by
        # the memory helpers. Check every finite fuel. A true guard after
        # the last iteration emits a cutoff. EffectRuntime.guarded aborts on it.
        frame = self.frames
        self.frames += 1
        old = self.env
        names = sorted(set(assigned(body,self.c)) & old.keys())
        init = tuple(old[k] for k in names)
        self.env = old.copy()
        for j,k in enumerate(names):
            self.env[k] = ("carry",frame,j)
        def condition():
            steps,vs,_ = self.child(guard)
            check(not steps,"impure while")
            saved,self.env = self.env,vs
            tick = self.calls
            q = self.expr(test)
            check(tick==self.calls,"impure limit")
            self.env = saved
            return q
        q = condition()
        ops,env,_ = self.child(body)
        end = tuple(term("ite",q,env[k],self.env[k]) for k in names)
        self.out.append(("loop",frame,0,("-",("budget",frame),1),1,init,
                         (("branch",q,ops,()),),end))
        self.env = old
        for j,k in enumerate(names):
            self.env[k] = ("exit",frame,j)
        self.out.append(("branch",condition(),(("cutoff",),),()))

    def search(self,k,guard,advance):
        # The single PNEXT loop increments one scalar until the upper bound
        # or the first active element. Keep the scalar fixed after a hit.
        fid = self.frames
        self.frames += 1
        old = self.env
        before = self.read(k)
        cur = ("carry",fid,0)
        self.env = {**old,k:cur}
        calls,locals_,_ = self.child(guard)
        check(len(calls)==1 and calls[0][0]=="branch" and not calls[0][3],"while branch")
        _,test,yes,_ = calls[0]
        check(test[:2]==("<",cur) and len(yes)==1 and yes[0][0]=="call"
              and yes[0][2]=="zActivePredicateElement" and yes[0][3][1]==cur,"while test")
        cond = locals_["$guard"] if not self.c else locals_[self.condition]
        more = ("not",("reply",yes[0][1]))
        check(cond==("andThen",test,more),"while value")
        ops,end,_ = self.child(advance)
        check(not ops and end[k]==("+",cur,1) and
              ((set(assigned(guard+advance,self.c)) & set(old))-{k})==set(),"while update")
        active = ("==",cur,("index",fid))
        loop = (("branch",active,yes,()),)
        back = (("ite",("andThen",active,more),end[k],cur),)
        self.out.append(("loop",fid,before,("-",test[2],1),1,(before,),loop,back))
        self.env = old
        self.env[k] = ("exit",fid,0)

    def expr(self,e):
        op,*a = e
        if op=="var":
            return self.read(a[0])
        if op=="lit":
            return int(a[0],0)
        if op=="unit":
            return "UNIT"
        if op=="wireXor":
            return term("EOR",*map(self.expr,a))
        if op=="call":
            return self.call(*a)
        if op=="if":
            return self.branch(*a)
        if op in ("+","-","*","==","!=","<",">","<=",">=","<<",">>","not","neg",
                  "slice","at","undef","&","|","@","with","tuple","wireDiv"):
            return term(op,*(self.expr(x) for x in a))
        raise ValueError("expression "+op)


class Sail(Projection):
    c = False

    def call(self,k,raw):
        args = tuple(map(self.expr,raw))
        if k=="X_read" and args==(31,64):
            return 0
        if k=="return":
            check(self.sig["name"].endswith("_system_hints") and not args,"early return")
            return "UNIT"
        if k.startswith("Mk_") and len(args)==1 and args[0]==0:
            return 0
        if k in ("MemCpyZeroSizeCheck","MemSetZeroSizeCheck"):
            return "false"
        if k=="MaxBlockSizeCopiedBytes":
            return 1
        if k in ("Hint_Yield","Hint_DGH","Hint_CLRBHB","SendEvent","ConsumptionOfSpeculativeDataBarrier",
                 "GCSSynchronizationBarrier","ProfilingSynchronizationBarrier","SynchronizeContext",
                 "TraceSynchronizationBarrier","InstructionSynchronizationBarrier",
                 "EncodingSpecificOperations","SynchronizeErrors","CommitTransactionalWrites",
                 "ClearExclusiveLocal","SpeculativeStoreBypassBarrierToVA",
                 "SpeculativeStoreBypassBarrierToPA","StartTrackingTransactionalReadsWrites"):
            return "UNIT"
        if k in ("ProcessorID","ExclusiveMonitorsStatus"):
            return 0
        if k=="BigEndianReverse":
            return term(k,*args)
        if k=="Replicate" and len(args)==1:
            return term("sizedRepeat",self.read("VL"),*args)
        if k=="div":
            return term("DIV",*args)
        if k=="Real":
            return term(k,*args)
        if k=="Align":
            return term("Align",*args)
        if k=="pow2":
            return term("pow2",*args)
        if k=="throw":
            check(raw[0][0]=="call" and raw[0][1] in ("Error_Undefined","Error_Unpredictable"),"other throw")
            self.out.append(("throw",args[0]))
            return "UNIT"
        if k=="constraint":
            v, = args
            return v
        if k=="negate":
            return term("neg",*args)
        if k=="assert":
            return self.request("assert",args)
        if k in PURE:
            return term(k,*args)
        return self.request(encode(k),args)

    def expr(self,e):
        if e[0]=="if" and e[1] in flow.GUARDS:
            g = flow.Source(self.events,self.stores)
            g.finite = self.sig["finite"]
            test = g.values(e[1])
            if len(test)==1:
                for x in walk(e[1]):
                    if x[0]=="var":
                        check(self.sig["parameters"][self.read(x[1])[1]][0]==x[1]
                              and self.read(x[1])[0]=="arg","guard shadowed")
                arm = e[2] if True in test else e[3]
                return self.block(arm) if not arm or type(arm[0])==tuple else self.expr(arm)
        if (e[0]=="at" and e[2][0]=="var" and e[2][1] in
                ("TGE","EE","SDD","FnXS","BSU","HCE","HCD","SPAN","E2H","Exclude",
                 "BS","NS","RRND","TAG","IESB","SMD","SCD","NMEA","TALLINT","TME",
                 "TME0","TMT0","TMT","N","Z","C","V")):
            return ("get_"+e[2][1],self.expr(e[1]))
        if e[0]=="typed":
            check(e[2]=="bool" and e[1][0]=="case" and e[1][2]==(
                (("bitzero","_","bitzero","bitzero"),(("eval",("var","true")),)),
                ("_",(("eval",("var","false")),))),"boolean mask")
            v = self.expr(e[1][1])
            return ("andThen",("==",("slice",v,3,3),0),("==",("slice",v,1,0),0))
        if e[0]=="block":
            return self.block(e[1])
        if e[0]=="member" and e[2]=="bits":
            return self.expr(e[1])
        if e[0]=="with" and e[2]==e[3]==("var","QC"):
            return ("setQC",self.expr(e[1]),self.expr(e[4]))
        if e[0]=="wirePower" and e[1]==("lit","2"):
            return term("pow2",self.expr(e[2]))
        if e[0]=="pack" and e[1][0]=="at":
            v,i = map(self.expr,e[1][1:])
            return ("slice",v,i,i)
        if e[:2]==("call","ConstrainUnpredictableBool"):
            check(e[2] in [(("var","Unpredictable_"+k),) for k in
                             ("CHECKSPNONEACTIVE","SVELDNFDATA","SVELDNFZERO","WFxTDEBUG","IESBinDebug")],"other constraint")
            return "false"
        if e[0]=="in":
            check(e[2][0]=="set" and e[1][0]=="var","membership")
            lhs = self.expr(e[1])
            values = [("==",lhs,self.expr(v)) for v in e[2][1]]
            x = values[-1]
            for v in reversed(values[:-1]):
                x = term("ite",v,"true",x)
            return x
        if e[0] in ("&","|") and (e[2][0] in (">","<",">=","<=","==","!=") or
                e[1][0] in (">","<",">=","<=","==","!=","in") or
                (e[1][0]=="var" and e[1][1] in ("last","break","prow_0","prow_1","acquire")) or
                (e[1][0]=="&" and e[1][1]==("var","prow_0")) or
                (e[2][0] in ("&","|") and e[2][1][0] in ("==","!=")) or
                (e[2][0]=="var" and e[2][1] in ("fault","faulted","sat1","sat2","active","last")) or
                (e[2][0]=="call" and e[2][1] in ("ActivePredicateElement","ConstrainUnpredictableBool",
                    "AnyActiveElement","AlignmentEnforced","is_ones_subrange","IsMerging","not_bool","not","GCSPCREnabled",
                    "AArch32_SysRegReadCanWriteAPSR","AArch64_IsUnprivAccessPriv","EL2Enabled","IsHCRXEL2Enabled","HaveFeatXS","BRBEBranchOnISB","AArch64_HVCEnabled"))):
            yes = (("eval",e[2]),)
            if e[0]=="&":
                return self.branch(e[1],yes,(("eval",("var","false")),))
            return self.branch(e[1],(("eval",("var","true")),),yes)
        if e[0]=="undefined":
            t = e[1]
            if t==("var","int"):
                return 0
            if t==("var","bool"):
                return "false"
            if t[0]=="var" and t[1] in ("MBReqDomain","MBReqTypes","ELR_hyp_Type","GCSInstruction",
                                          "Constraint","AccessDescriptor"):
                return ("initial_"+t[1],)
            if t[:2]==("call","range"):
                return 0
            check(t[:2]==("call","vector") and t[2][1][:2]==("call","bits"),"vector type")
            return ("vector",self.expr(t[2][0]),("undef",self.expr(t[2][1][2][0])))
        if e[0]=="let":
            _,k,x,b = e
            check(k in self.env and self.env[k]==self.expr(x),"let shadow")
            return self.block(b)
        if e[0]=="if" and e[2] and isinstance(e[2][0],str):
            return self.branch(e[1],(("eval",e[2]),),(("eval",e[3]),))
        return super().expr(e)

    def block(self,block):
        result = "UNIT"
        for e in block:
            op,*a = e
            result = "UNIT"
            if op=="assign":
                k,x,_ = a
                if k=="$guard":
                    self.env[k] = self.expr(x)
                    continue
                key = ".".join(map(encode,k.split(".")))
                if k.endswith(".first"):
                    base = k.split(".")[0]
                    self.env[base] = ("setFirst",self.read(base),self.expr(x))
                elif key in self.stores:
                    self.out.append(("write",key,self.expr(x)))
                else:
                    self.env[k] = self.expr(x)
            elif op=="pairwrite":
                check(a[0]==("@",("var","y"),("var","x")) and
                      "sha1" in self.sig["name"].lower(),"unexpected pair assignment")
                v = self.expr(a[1])
                self.env["y"] = ("slice",v,159,128)
                self.env["x"] = ("slice",v,127,0)
            elif op=="flags":
                val = self.expr(a[0])
                for j,k in enumerate("NZCV"):
                    self.out.append(("write","zPSTATE.z"+k,("slice",val,3-j,3-j)))
            elif op=="eval":
                result = self.expr(a[0])
            elif op=="match":
                value,arms = a
                enum = tuple(x for x,_ in arms)
                check(value[0]=="var" and len(enum)==len(set(enum)),"match default")
                if any(type(x)==tuple for x in enum):
                    self.env["wireBound"] = self.expr(value)
                    value = ("var","wireBound")
                if enum[-1]!="_":
                    check(all(isinstance(x,str) and x.split("_")[0]==enum[0].split("_")[0]
                              for x in enum) or enum==("0b00","0b01","0b10","0b11") or
                          enum==("0b0","0b1"),"mixed match")
                rhs = arms[-1][1]
                for pat,yes in reversed(arms[:-1]):
                    if type(pat)==tuple and pat[0]=="bound":
                        q = pat[1]
                    elif type(pat)==tuple:
                        check(set(pat)<={"bitzero","bitone","_"} and len(pat)==5,"bit pattern")
                        n = pat.index("_")
                        check(set(pat[n:])=={"_"} and n>0,"nonprefix pattern")
                        expected = int("".join(str(int(x=="bitone")) for x in pat[:n]),2)
                        q = ("==",("slice",value,("lit","4"),("lit",str(5-n))),("lit",str(expected)))
                    elif pat[0].isdigit():
                        q = ("==",value,("lit",pat))
                    else:
                        self.env[pat] = encode(pat)
                        q = ("==",("var",pat),value)
                    rhs = (("if",q,yes,rhs),)
                result = self.block(rhs)
            elif op=="tuple":
                names,x,block = a
                v = self.expr(x)
                for i,k in enumerate(names):
                    if k!="_":
                        self.env[k] = v[i+1] if v[0]=="tuple" else ("field",v,i)
                if block:
                    result = self.block(block)
            elif op=="replace":
                target,x = a
                check(target[0] in ("at","slice") and target[1][0]=="var","not a vector")
                if target in (("at",("var","SCR"),("var","NS")),
                              ("at",("var","RGSR_EL1"),("var","TAG"))):
                    dst = encode(target[1][1])+".zbits"
                    self.out.append(("write",dst,("with",self.read(target[1][1]+".bits"),
                                                  0 if dst=="zSCR.zbits" else 3,0,self.expr(x))))
                    continue
                if target==("at",("var","FPSR"),("var","QC")):
                    self.out.append(("write","zFPSR.zbits",("with",self.read("zFPSR.zbits"),
                                                          27,27,self.expr(x))))
                    continue
                name = target[1][1]
                k = ".".join(map(encode,name.split(".")))
                op = "put" if target[0]=="at" else "with"
                if target[0]=="at" and x[:2]==("call","Bit"):
                    op = "update"
                v = term(op,*map(self.expr,target[1:]),self.expr(x))
                if k in self.stores:
                    self.out.append(("write",k,v))
                else:
                    self.env[name] = v
            elif op=="if":
                result = self.expr(e)
            elif op=="while":
                if "_memory_mcpymset_" in self.sig["name"]:
                    self.bounded((),a[0],a[1])
                    continue
                check(a[0][:2]==("&",("<",("var","next"),("var","elements"))),"while")
                self.search("next",(("assign","$guard",a[0],True),),a[1])
            elif op=="each":
                var,lo,hi,step,order,body = a
                first,last,d = map(self.expr,(lo,hi,step))
                check(d==1,"step")
                self.loop(var,first,last,1 if order=="inc" else -1,body)
            else:
                raise ValueError("statement "+op)
        return result


class C(Projection):
    c = True

    def width(self,x):
        if type(x)!=tuple:
            return 1 if x==1 else 16 if x==0 and "_VFMA_bf" in self.sig["name"] else None
        if x[0]=="arg":
            ty = self.sig["parameters"][x[1]][2]
            m = re.fullmatch(r"bits\((\d+)\)",ty)
            if m:
                return int(m[1])
        if x[0]=="slice" and all(type(n)==int for n in x[2:]):
            return x[2]-x[3]+1
        if x[0]=="@" and self.width(x[1]) is not None and self.width(x[2]) is not None:
            return self.width(x[1])+self.width(x[2])
        if x[0] in ("get_N","get_Z","get_C","get_V"):
            return 1
        if x[0]=="reply" and x[1] in self.replies:
            name,args = self.replies[x[1]]
            if name=="zIsZeroBit" or name in {"zPSTATE.z"+k for k in "NZCV"}:
                return 1
            if name in ("zR_read","zS_read","zMemA_read","zMemU_read__1"):
                return 32
            if name in ("zROL","zROR"):
                return self.width(args[0])
        if x[0]=="EOR":
            return self.width(x[1])
        return None


    def expr(self,e):
        if e[0]=="|":
            lhs,rhs = map(self.expr,e[1:])
            if (type(lhs)==tuple and lhs[:2]==("<<",0) and lhs[2]==1 and
                    type(rhs)==tuple and rhs[0]=="field" and rhs[2]==1):
                return ("@",0,rhs)
            if (type(lhs)==tuple and lhs[0]=="<<" and lhs[2]==2 and rhs==0 and
                    any(k in self.sig["name"] for k in ("integer_logical","VJCVT","float_convert_int"))):
                return ("@",lhs[1],0)
            if (type(lhs)==tuple and lhs[:2]==("<<",0) and lhs[2]==16 and
                    self.sig["name"].startswith("execute_aarch32_instrs_V") and
                    type(rhs)==tuple and rhs[0]=="reply"):
                return term("@",0,rhs)
            if type(lhs)==tuple and lhs[0]=="<<" and self.width(rhs)==lhs[2]:
                return term("@",lhs[1],rhs)
            return term("|",lhs,rhs)
        if e[0]=="&":
            lhs,rhs = map(self.expr,e[1:])
            if rhs==2**56-1 and type(lhs)==tuple and lhs[0]=="+" and all(
                    type(w)==tuple and w[0]=="slice" and w[2:]==(55,0) for w in lhs[1:]):
                self.wraps.append((lhs,rhs))
                return lhs
            if (rhs==65535 and type(lhs)==tuple and lhs[0]=="+" and self.sig["name"] in
                    ("execute_aarch32_instrs_SXTAB16_Op_A_txt","execute_aarch32_instrs_UXTAB16_Op_A_txt")):
                self.wraps.append((lhs,rhs))
                return lhs
            if rhs in (2**32-1,2**64-1) and type(lhs)==tuple and lhs[0] in (
                    "+","-","not_vec","&","|","EOR","<<"):
                name = self.sig["name"]
                narrow = ((name.startswith("execute_aarch32_") and not
                           (lhs[0]=="not_vec" and name.startswith("execute_aarch32_instrs_V")))
                          or ("_vector_crypto_" in name and "_sha512_" not in name))
                check(rhs==(1<<(32 if narrow else 64))-1,"wrong word mask")
                self.wraps.append((lhs,rhs))
                return lhs
            return term("&",lhs,rhs)
        return super().expr(e)


    def call(self,k,raw):
        dest = None
        if raw and raw[0][0]=="ref":
            dest,raw = raw[0][1],raw[1:]
            check(dest not in self.stores or dest in ("zTSTATE.zdepth","zTSTATE.zRt"),
                  "global reference")
        if k=="CONVERT_OF:sail_int:sail_string":
            check(dest and raw==(("string",'"18446744073709551616"'),),"unexpected integer text")
            self.env[dest] = 1<<64
            return "UNIT"
        if k=="sail_assert":
            check(raw[1][0]=="string" and len(raw)==2,"assert arguments")
            return self.request("assert",(self.expr(raw[0]),))
        if k.startswith(("CREATE:","RECREATE:","KILL:")):
            check(dest and not raw,"bad lifetime operation")
            self.env.pop(dest,None)
            return "UNIT"
        args = tuple(map(self.expr,raw))
        if k=="append_sf":
            check(args[2]==32,"suffix width")
            v = term("@",args[0],args[1])
        elif k.startswith("z_get_") and k not in self.events:
            check(len(args)==1,"accessor")
            v = term("get_"+k.split("_")[-1],*args)
        elif k.startswith("zundefined_"):
            check(args==("UNIT",),"undefined constructor")
            v = ("initial_"+k[11:],)
        elif k=="append_fs":
            check(args[1]==32,"prefix width")
            v = term("@",args[0],args[2])
        elif k=="z_update_FPSCR_Type_QC":
            v = term("setQC",*args)
        elif k=="zReplicate__1":
            v = term("sizedRepeat",*args)
        elif k=="wireNot":
            self.wraps.append(("complement",args))
            v = term("not_vec",*args)
        elif k=="update_fbits" and args[:2]==(0,0):
            bit = args[2]
            check(type(bit)==tuple and bit[0] in ("slice","at"),"bit pack")
            if bit[0]=="slice":
                check(bit[2]==bit[3],"pack width")
            v = ("slice",bit[1],bit[2],bit[2])
        elif k=="append_64":
            check(args[1]==0 and (args[0]==0 or args[0][0]=="Zeros"),"other append")
            check(raw[0]==("var",dest) and dest in self.zero_width,"unknown zero prefix")
            v = ("Zeros",self.zero_width[dest]+64)
        elif k.startswith("CONVERT_OF:"):
            _,dst,src = k.split(":")
            if dst in ("mach_int","sail_int"):
                check((dst,src) in (("mach_int","sail_int"),("sail_int","mach_int")) and
                      len(args)==1,"integer conversion")
            elif src=="fbits":
                check(len(args)==3 and args[2]=="true" and isinstance(args[1],int) and
                      0<=args[1]<=64,"constant width")
            else:
                check(args[1:]==("true",),"order")
            self.casts.append((k,args[1:]))
            v = args[0]
        elif k.startswith("COPY:") or k in ("INT64_C","UINT64_C","z__id"):
            v, = args
        elif k in self.events:
            v = self.request(k,() if args==("UNIT",) else args)
        else:
            check(k in OP,"unknown "+k)
            v = term(OP[k],*args)
        if dest is None:
            return v
        if dest in self.stores:
            self.out.append(("write",dest,v))
            return "UNIT"
        self.zero_width.pop(dest,None)
        if k=="CONVERT_OF:lbits:fbits" and v==0:
            self.zero_width[dest] = args[1]
        if k=="append_64":
            self.zero_width[dest] = v[1]
        self.env[dest] = v
        return "UNIT"

    def block(self,block):
        i = 0
        labels = {x[1]:j for j,x in enumerate(block) if x[0]=="label"}
        while i<len(block):
            op,*a = block[i]
            i += 1
            if op=="declare":
                self.env.pop(a[0],None)
                if a[1]=="unit":
                    self.units.add(a[0])
            elif op=="assign":
                check(a[0]!="have_exception","nonlocal assignment")
                if a[0].endswith(".zbits") and a[0] not in self.stores:
                    self.env[a[0][:-6]] = self.expr(a[1])
                elif a[0].endswith(".zfirst"):
                    base = a[0].split(".")[0]
                    self.env[base] = ("setFirst",self.read(base),self.expr(a[1]))
                elif a[0] in self.stores:
                    self.out.append(("write",a[0],self.expr(a[1])))
                else:
                    self.env[a[0]] = self.expr(a[1])
            elif op=="eval":
                if a[0][0:2]==("call","COPY:zexception"):
                    target,src = a[0][2]
                    check(target==("var","current_exception") and
                          block[i]==("assign","have_exception",("var","true"),False) and
                          block[i+1][0]=="eval" and block[i+1][1][:2]==("call","COPY:sail_string") and
                          block[i+2][0]=="eval" and block[i+2][1][:2]==("call","KILL:zexception") and
                          block[i+3][0]=="goto" and block[i+3][1].startswith("end_block_exception_"),
                          "bad throw")
                    self.out.append(("throw",self.expr(src)))
                    break
                self.expr(a[0])
            elif op=="return":
                check(a[0][0]=="var","result expression")
                break
            elif op=="label":
                start, = a
                if start.startswith("while_"):
                    ends = [(j,n) for n,j in labels.items() if n.startswith("wend_") and j>i
                            and block[j-1]==("goto",start)]
                    (stop,key), = ends
                    check(block[stop-1]==("goto",start),"while back")
                    pos, = [p for p in range(i,stop) if block[p][0]=="if" and
                            block[p][2:]==((("goto",key),),())]
                    test = block[pos][1]
                    check(test[0]=="not" and test[1][0]=="var","while condition")
                    self.condition = test[1][1]
                    inc = block[pos+1:stop-1]
                    if "_memory_mcpymset_" in self.sig["name"]:
                        self.bounded(block[i:pos],test[1],inc)
                        i = stop+1
                        continue
                    ident, = set(assigned(inc,True)) & self.env.keys()
                    self.search(ident,block[i:pos],inc)
                    i = stop+1
                elif start.startswith("for_start_"):
                    _,test,yes,no = block[i]
                    check(block[i][0]=="if" and test[0] in ("<",">") and test[1][0]=="var" and not no
                          and len(yes)==1 and yes[0][0]=="goto","test")
                    var = test[1][1]
                    iend = labels[yes[0][1]]
                    check(iend>i+2 and block[iend-1]==("goto",start),"back edge")
                    bump = block[iend-2]
                    check(bump[:2]==("assign",var) and bump[2][:2]==("+" if test[0]==">" else "-",test[1]),"increment")
                    body = block[i+1:iend-2]
                    check(not ({test[2],bump[2][2]} & {("var",k) for k in assigned(body,True)}),
                          "variant limit")
                    check(self.expr(bump[2][2])==1,"bad increment")
                    self.loop(var,self.read(var),self.expr(test[2]),1 if test[0]==">" else -1,body)
                    i = iend+1
            elif op=="goto":
                if a[0].startswith("end_function_") and self.sig["name"].endswith("_system_hints"):
                    break
                check(a[0].startswith("finish_match_") and labels[a[0]]>=i,"unexpected jump")
                i = labels[a[0]]+1
            elif op=="if":
                if (a[1] and a[1][0][0]=="goto" and a[1][0][1].startswith("case_")
                        and a[0][0] in ("!=","not")):
                    check(len(a[1])==1 and not a[2] and a[0][1][0]=="var","other pattern")
                    pos = labels[a[1][0][1]]
                    last = pos-1
                    if a[0][1]==("var","zSystemHintOp_NOP"):
                        check(block[i][0]=="assign" and block[i][2]==("var","UNIT") and
                              block[i+1][0]=="goto" and block[i+1][1]==block[i+4][1] and
                              block[i+5][0]=="goto" and block[i+5][1].startswith("end_function_")
                              and pos==i+7,"NOP return")
                        last = i+2
                    check(block[last][0]=="goto" and block[last][1].startswith("finish_match_"),
                          "missing match transfer")
                    stop = labels[block[last][1]]
                    if a[0][0]=="!=":
                        k = a[0][1][1]
                        check(k not in self.env and k.startswith("z") and k[1].isupper(),"case constant")
                        self.env[k] = k
                        q = ("==",*a[0][1:])
                    else:
                        q = a[0][1]
                    self.branch(q,block[i:i+1 if last!=pos-1 else last],block[pos+1:stop+1])
                    i = stop+1
                elif a[0]==("var","have_exception"):
                    check(not a[2] and any(x[0]=="goto" for x in a[1]),"nonterminal pending")
                else:
                    self.branch(*a)
            else:
                raise ValueError("generated "+op)
        return "UNIT"


def normalize(block):
    # Number mutable cells by their first occurrence in an observed value.
    # A cell needed by a loop exit also needs its initial and successor terms.
    choices = {}
    todo = []
    def visit(e):
        if not isinstance(e,tuple) or not e:
            return
        if e[0] in ("carry","exit"):
            _,i,j = e
            table = choices[i]
            if j not in table:
                table[j] = len(table)
                todo.append((i,j))
        elif e[0]=="loop":
            _,i,lo,hi,inc,init,body,end = e
            choices[i] = {}
            steps[i] = init,end
            visit((lo,hi,inc,body))
        else:
            for x in e:
                visit(x)
    def number(e):
        if not isinstance(e,tuple) or not e:
            return e
        if e[0] in ("carry","exit"):
            return (e[0],e[1],choices[e[1]][e[2]])
        if e[0]=="loop":
            _,i,lo,hi,inc,init,body,end = e
            def vector(xs):
                return tuple(number(xs[j]) for j in choices[i])
            return ("loop",i,number(lo),number(hi),number(inc),vector(init),number(body),vector(end))
        return tuple(map(number,e))
    steps = {}
    visit(tuple(block))
    for i,j in todo:
        for xs in steps[i]:
            visit(xs[j])
    return number(tuple(block))
