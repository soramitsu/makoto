"""Read the FPToFixed arithmetic, classification fields and exception sites."""
import re

from open_operands import check
from operand_proofs import digest

WIDTHS = [(16,5,10,15),(32,8,23,127),(64,11,52,1023)]
DIRECTIONS = ("TIEEVEN","POSINF","NEGINF","ZERO","TIEAWAY")
EVENTS = ("InvalidOp","DivideByZero","Overflow","Underflow","Inexact","InputDenorm")
BODIES = ("FPToFixed","FPUnpack__1","FPUnpackBase","FPUnpackBase__1","SignedSatQ","UnsignedSatQ",
          "SatQ","FPProcessException","AArch64_FPTrappedException","ExceptionSyndrome")
ARITH = {"real_power":"pow","mult_real":"mul","sub_real":"sub","add_real":"add",
         "to_real":"real","sail_unsigned":"uint","sub_int":"sub","add_int":"add",
         "neg_int":"neg","neg_real":"neg","round_down":"floor","pow2":"pow2"}


def function(source,k):
    i = source.index("function "+k+" ")
    return source[i:source.index("\n}",i)+2]


def sequence(text,*items):
    """Check ordered, nonoverlapping patterns. Retain the matched spans."""
    start,spans = 0,[]
    for item in items:
        found = re.compile(item).search(text,start)
        check(found is not None,"missing "+item[:100])
        spans.append((found.start(),found.end()))
        start = found.end()
    return spans


class Expression:
    """Precedence parser for the exact Sail arithmetic used by these branches."""
    prec = {"+":1,"-":1,"*":2,"^":3}
    operators = {"+":"add","-":"sub","*":"mul","^":"pow"}
    functions = {"Real":"real","UInt":"uint","negate":"neg","RoundDown":"floor","pow2":"pow2"}

    def __init__(self,text):
        self.stream = re.findall(r"\d+\.\d+|\w+|\S",text)+[""]

    def expr(self,minimum=0):
        token = self.stream.pop(0)
        if token=="(" or token in self.functions:
            if token!="(":
                check(self.stream.pop(0)=="(","missing argument")
            left = self.expr()
            check(self.stream.pop(0)==")","missing close")
            if token!="(":
                fn = self.functions[token]
                left = -left if fn=="neg" and type(left) is int else (fn,left)
        elif token.isdigit():
            left = int(token)
        else:
            check(re.fullmatch(r"\w+|\d+[.]\d+",token),"unsupported arithmetic token")
            left = token
        while self.prec.get(self.stream[0],-1)>=minimum:
            op = self.stream.pop(0)
            left = (self.operators[op],left,self.expr(self.prec[op]+1))
        return left

    def parse(self):
        value = self.expr()
        check(self.stream==[""],"unparsed Sail operand")
        return value


def expression(text):
    return Expression(text).parse()


def term(x,env):
    x = x.strip()
    if x.startswith('"') and x.endswith('"'):
        return x[1:-1]
    if number:=re.fullmatch(r"(?:U?INT64_C)\((-?\d+)\)",x):
        return int(number[1])
    if field:=re.fullmatch(r"z(exp|frac)(16|32|64)(?:shadowz3\d+)?",x):
        return field[1]+field[2]
    if x in env:
        return env[x]
    return x


def assignments(body):
    """Resolve straight-line operands of arithmetic writes within each branch.

    Retain all alternatives when the destination is written more than
    once. The caller checks the branch predicates and the write order.
    """
    env = {"zN":"N","zi":"i","zfbits":"fbits","zvalue_name":"value_name"}
    for raw in body.splitlines():
        line = raw.strip()
        if m:=re.fullmatch(r"CONVERT_OF\(([^)]*)\)\(&(\w+), (.+)\);",line):
            conv,dst,args = m.groups()
            if conv=="lbits, fbits":
                src,sz,bit = [arg.strip() for arg in args.split(",")]
                x = term(src,env)
                if f:=re.fullmatch(r"(exp|frac)(16|32|64)",str(x)):
                    index = 1 if f[1]=="exp" else 2
                    size = next(row[index] for row in WIDTHS if row[0]==int(f[2]))
                    check(term(sz,env)==size and bit=="true","wrong fraction conversion")
                env[dst] = x
            elif conv in ("real, sail_string","sail_int, mach_int"):
                env[dst] = term(args,env)
            continue
        if m:=re.fullmatch(r"(\w+) = CONVERT_OF\(mach_int, sail_int\)\((\w+)\);",line):
            env[m[1]] = term(m[2],env)
            continue
        if m:=re.fullmatch(r"COPY\((real|sail_int)\)\(&(\w+), ([^)]*)\);",line):
            dst,x = m[2],m[3]
            if x.endswith(".ztup2") and dst=="zvalue_name":
                x = "value_name"
            env[dst] = term(x,env)
            yield dst,"copy",env[dst]
            continue
        if m:=re.fullmatch(r"(\w+)\(&(\w+), (.+)\);",line):
            fn,dst,args = m.groups()
            if fn in ARITH:
                values = [term(x,env) for x in args.split(",")]
                result = (ARITH[fn],*values)
                env[dst] = result
                yield dst,fn,result


def unpack(sail,c):
    values = re.findall(r"^\s*value_name = (.*?);?$",sail,re.M)
    check(values.pop()=="neg_real(value_name)","missing source sign")
    original = list(map(expression,values))
    emitted = [expr for dest,fn,expr in assignments(c) if dest=="zvalue_name" and fn!="neg_real"]
    check(original==emitted,"different unpack arithmetic")
    expected,kinds,offsets = [],[],[]
    for w,e,f,bias in WIDTHS:
        part = ("mul",("real",("uint","frac"+str(w))),("pow","2.0",-f))
        exp = ("sub",("uint","exp"+str(w)),bias)
        # Width 16 combines exponent-zero and FZ16. Wider paths have
        # a second zero assignment for flushed subnormal values.
        zeros = 1 if w==16 else 2
        expected += ["0.0"]*zeros+[("mul",("pow","2.0",1-bias),part),
                                  ("pow","2.0",1000000),"0.0",("mul",("pow","2.0",exp),("add","1.0",part))]
        kinds += ["Zero"]*zeros+["Denormal","Infinity","QNaN","SNaN","Nonzero"]
        offsets.append((w,e,f,bias))
        check(f"fpval[{w-1}]" in sail and f"fpval[{w-2} .. {f}]" in sail and
              f"fpval[{f-1} .. 0]" in sail and f"frac{w}[{f-1}]" in sail,"bad Sail field")
        sequence(c,rf"UINT64_C\(1\) & \(zfpval.bits >> INT64_C\({w-1}\)\)",
                 rf"zexp{w}\w* = \(safe_rshift\(UINT64_MAX, 64 - {e}\) & \(zfpval.bits >> INT64_C\({f}\)\)\);",
                 rf"zfrac{w}\w* = \(safe_rshift\(UINT64_MAX, 64 - {f}\) & \(zfpval.bits >> INT64_C\(0\)\)\);",
                 rf"UINT64_C\(1\) & \(zfrac{w}\w* >> INT64_C\({f-1}\)\)")
    check(expected==original,"unrecognized number representation")
    check(re.findall(r"zfptype = zFPType_(\w+)",c.replace("Nonzzero","Nonzero"))==kinds,"different type codes")
    check(re.findall(r"\bFPType_(\w+)",sail)==kinds,"wrong Sail type order")
    check(re.findall(r"z_get_FPCRType_(\w+)\(",c)==["FIZ","FZ","AH","FZ16","AHP"],"wrong controls")
    check(re.findall(r"zFPProcessException\(zFPExc_(\w+),",c)==["InputDenorm"]*2,"unexpected denormal event")
    sequence(c,r"zHaveAltFP\(UNIT\)",r"zUsingAArch32\(UNIT\)",r"not\(zisbfloat16\)",
             r"z_get_FPCRType_FZ16",r"z_get_FPCRType_AHP",
             *([r"if \(zfzz\)",r"if \(zfpexc\)",r"zFPProcessException\(zFPExc_InputDenorm,",r"if \(have_exception\)"]*2),
             r"zsign == UINT64_C\(0b1\)",r"neg_real\(&zvalue_name, zvalue_name\)")
    return dict(fields=offsets,kinds=kinds,terms=emitted)


def saturation(sail,c,unsigned):
    # Compare the tested limits and the assigned limits separately.
    high = ("sub",("pow2","N" if unsigned else ("sub","N",1)),1)
    low = 0 if unsigned else ("neg",("pow2",("sub","N",1)))
    bounds = [expression(x) for x in re.findall(r"if i [<>] (.+?) then",sail)]
    values = [expression(x) for x in re.findall(r"^\s*result = ([^;\n]+);",sail,re.M)]
    # The source spells the negative bound as 2 ^ (N-1).
    lower = 0 if unsigned else ("neg",("pow",2,("sub","N",1)))
    check(bounds==[high,lower] and values==[high,lower,"i"],"unexpected saturation source")
    check("return((result[N - 1 .. 0], saturated))" in sail,"wrong saturation result")
    check(re.findall(r"saturated = (true|false)",sail)==["true","true","false"],"wrong saturation flag")
    comp = re.findall(r"(\w+) = (gt|lt)\(zi, (\w+)\);",c)
    check([x[1] for x in comp]==["gt","lt"],"unexpected saturation comparisons")
    ((condHi,_,top),(condLo,_,bottom)) = comp
    target = re.search(r"COPY\(sail_int\)\(&(\w+), zi\)",c)[1]
    assigned = list(assignments(c))
    def writes(dst):
        return [value for variable,op,value in assigned if variable==dst]
    check(writes(top)==[high],"wrong upper bound")
    if unsigned:
        check(f"(&{bottom}, INT64_C(0));" in c and
              c.count(f"(&{target}, INT64_C(0));")==2,"unsigned minimum")
        check(writes(target)==[high,"i"],"unsigned saturation")
    else:
        check(writes(bottom)==[low] and writes(target)==[high,low,"i"],"signed saturation")
    alias = re.search(rf"COPY\(sail_int\)\(&(\w+), {target}\);",c)[1]
    last,first = re.search(rf"zinteger_subrange\(&\w+, {alias}, (\w+), (\w+)\);",c).groups()
    check(writes(last)==[("sub","N",1)] and f"(&{first}, INT64_C(0));" in c,"wrong integer slice")
    sequence(c,rf"if \({condHi}\)",r"zsaturated = true;",rf"if \({condLo}\)",
             r"zsaturated = true;",r"zsaturated = false;",r"zinteger_subrange\(",r"\.ztup1 = zsaturated;")
    return dict(low=low,high=high,result=target,comparison=comp)


def rounding(sail,c):
    scale = expression(re.search(r"let value_name : real = ([^;]+);",sail)[1])
    floor = expression(re.search(r"int_result : int = ([^;]+);",sail)[1])
    residual = expression(re.search(r"let error : real = ([^;]+);",sail)[1])
    check(scale==("mul","value_name",("pow","2.0","fbits")) and floor==("floor","value_name")
          and residual==("sub","value_name",("real","int_result")),"source floor terms")
    ((_,_,_),(_,_,_),(_,_,scaled),(integer,_,q),(_,_,_),(err,_,rem),(dst,_,incr),(copy,_,copied)) = assignments(c)
    check(scaled==scale and q==("floor",scale) and rem==("sub",scale,("real",q)) and err=="zerror"
          and dst==integer and incr==copied==("add",q,1),"C residual or increment changed")
    directions = re.findall(r"FPRounding_(\w+) => \{\n\s*round_up = ([^\n]+)",sail)
    tests = ["error > 0.5 | error == 0.5 & [int_result[0]] == 0b1","error != 0.0","false",
             "error != 0.0 & int_result < 0","error > 0.5 | error == 0.5 & int_result >= 0"]
    check(directions==list(zip(DIRECTIONS,tests,strict=True)),"source rounding controls")
    branch = re.compile(r"if \(\(zFPRounding_(\w+) != zrounding\)\) goto (\w+);")
    found = list(branch.finditer(c))
    check([m[1] for m in found]==list(DIRECTIONS),"rounding dispatch")
    controls = []
    finish = set()
    for i,m in enumerate(found):
        segment = c[m.end():c.index("\n  "+m[2]+":",m.end())]
        finish.update(re.findall(r"goto (finish_match_\d+);",segment))
        check(segment.count("zround_up = ")==1,"ambiguous round up")
        expected = [["gt_real","eq_real"],["zneq_anyzIrzK"],[],["zneq_anyzIrzK"],["gt_real","eq_real"]][i]
        gates = re.findall(r"(\w+) = (\w+)\(zerror, (\w+)\);",segment)
        check([op for _,op,_ in gates]==expected,"wrong comparison "+m[1])
        for pred,op,var in gates:
            literal = "0.0" if op=="zneq_anyzIrzK" else "0.5"
            check(f'CONVERT_OF(real, sail_string)(&{var}, "{literal}");' in segment,"wrong threshold")
        if i in (0,4):
            (gt,_,_),(eq,_,_) = gates
            block = re.search(rf"if \({gt}\) \{{\s*(\w+) = true;\s*\}} else \{{",segment)[1]
            sequence(segment,rf"if \({eq}\) \{{",rf"{block} = \w+;",rf"zround_up = {block};")
        if i==0:
            sequence(segment,r"INT64_C\(0\)\);",rf"zinteger_access\({integer}, \w+\);",
                     r"update_fbits\(\w+, INT64_C\(0\), \w+\);",r"== UINT64_C\(0b1\)")
        if i in (3,4):
            match = re.search(rf"(\w+) = (lt|gteq)\({integer}, (\w+)\);",segment)
            check(match and match[2]==("lt" if i==3 else "gteq") and
                  f"(&{match[3]}, INT64_C(0));" in segment,"wrong sign comparison")
            if i==3:
                sequence(segment,rf"if \({gates[0][0]}\)",rf"{match[1]} = lt",rf"zround_up = {match[1]};")
        if i==1:
            check("zround_up = zneq_anyzIrzK" in segment,"lost upward rounding")
        if i==2:
            check("zround_up = false;" in segment,"downward rounding adds one")
        controls.append(dict(mode=m[1],test=tests[i],gates=gates,body=digest(segment.encode())))
    check(len(finish)==1,"rounding branches do not rejoin")
    early = [r"zFPUnpack__1\(&\w+, zop, zfpcr, zfpexc\);",r"if \(have_exception\)",
             r"eq_zFPType\(zfptype, zFPType_SNaN\)",r"eq_zFPType\(zfptype, zFPType_QNaN\)",
             r"zFPProcessException\(zFPExc_InvalidOp, zfpcr\);",r"if \(have_exception\)"]
    sequence(c,r"zHaveAltFP\(UNIT\)",r"zUsingAArch32\(UNIT\)",r"z_get_FPCRType_AH\(zfpcr\)",
             r"zfpexc = not\(zaltfp\);",*early,r"real_power\(",r"round_down\(",r"sub_real\(",
             rf"{next(iter(finish))}: ;",r"if \(zround_up\)",rf"add_int\(&{integer}, {integer},",
             rf"zSatQ\(&\w+, {copy}, \w+, zis_unsigned\);",r"if \(zoverflow\)",
             r"zFPProcessException\(zFPExc_InvalidOp, zfpcr\);",r"if \(have_exception\)",
             r"zneq_anyzIrzK\(zerror,",r"zFPProcessException\(zFPExc_Inexact, zfpcr\);",r"if \(have_exception\)")
    check(re.findall(r"FPProcessException\(FPExc_(\w+), fpcr\)",sail)==["InvalidOp","InvalidOp","Inexact"]
          and c.count("zFPProcessException(")==3,"priority mismatch")
    return dict(scale=scale,floor=q,error=rem,rounding=controls)


def dispatch(sail,generated):
    sequence(sail["FPUnpack__1"],r"fpcr\[AHP\] = 0b0;",r"FPUnpackBase\(fpval, fpcr, fpexc\)")
    sequence(generated["FPUnpack__1"],r"INT64_C\(26\)",r"INT64_C\(26\)",r"UINT64_C\(0b0\)",
             r"vector_update_subrange_lbits\(",r"zFPUnpackBase\(&\w+, zfpval, \w+, zfpexc\)")
    sequence(sail["FPUnpackBase"],r"isbfloat16 : bool = false;",r"FPUnpackBase__1\(fpval, fpcr, fpexc, isbfloat16\)")
    sequence(generated["FPUnpackBase"],r"zisbfloat16 = false;",r"zFPUnpackBase__1\(&\w+, zfpval, zfpcr, zfpexc, zisbfloat16\)")
    sequence(sail["SatQ"],r"if is_unsigned then",r"UnsignedSatQ\(i, N\)",r"SignedSatQ\(i, N\)")
    sequence(generated["SatQ"],r"if \(zis_unsigned\)",r"zUnsignedSatQ\(&\w+, zi, zN\)",r"zSignedSatQ\(&\w+, zi, zN\)")


def exceptions(sail,generated):
    fp = generated["FPProcessException"]
    events = re.findall(r"FPExc_(\w+) => \{\s*cumul = (\d)",sail["FPProcessException"])
    check(events==list(zip(EVENTS,"012347",strict=True)),"exception bits")
    check(re.findall(r"zFPExc_(\w+) != zexcept",fp)==list(EVENTS[:-1]),"exception order")
    check(re.findall(r"zcumul = INT64_C\((\d)\);",fp)==list("0012347"),"sticky bits")
    sequence(fp,r"zcumulshadow\w+ \+ INT64_C\(8\)",r">> zenable",r"zHaveSME\(UNIT\)",
             r"zPSTATE.zSM",r"zIsFullA64Enabled\(UNIT\)",r"zaccumulated_exceptions = UINT64_C\(0x00\)",
             r"update_lbits\(",r"zUsingAArch32\(UNIT\)",r"zis_aseshadow\w+ = false;",
             r"zAArch64_FPTrappedException\(zis_aseshadow\w+, zaccumulated_exceptions\)",
             r"if \(have_exception\)",r"zFPSR.zbits;",r"update_lbits\(",r"zFPSR.zbits =")
    trap = generated["AArch64_FPTrappedException"]
    sequence(trap,r"zExceptionSyndrome\(",r"INT64_C\(23\)",r"update_lbits\(",
             r"INT64_C\(23\)",r"update_lbits\(",r"UINT64_C\(0b000\), UINT64_C\(3\)",
             r"zaccumulated_exceptions >> INT64_C\(7\)",r"zEL2Enabled\(UNIT\)",
             r"z_get_HCR_EL2_Type_TGE",r"zThisInstrAddr\(",r"zvect_offset = INT64_C\(0\);",
             r"zAArch64_TakeException\(\w+,",r"zAArch64_TakeException\(zEL2,",r"zAArch64_TakeException\(zEL1,")
    sequence(sail["AArch64_FPTrappedException"],r"except.syndrome\[23\] = Bit\(0b1\)",
             r"except.syndrome\[10 .. 8\] = __UNKNOWN_bits\(3\)",r"accumulated_exceptions\[7\]",
             r"accumulated_exceptions\[4 .. 0\]",r"ThisInstrAddr\(64\)",r"AArch64_TakeException\(PSTATE.EL",
             r"AArch64_TakeException\(EL2",r"AArch64_TakeException\(EL1")
    return dict(indices=events,selected=dict(accumulated=0,is_ase=False,unknown3=0))



def runtime(text):
    routines = {
        "real_power":[r"int64_t exp_si = mpz_get_si\(exp\);",r"mpz_set_ui\(mpq_numref\(\*rop\), 1\)",
                      r"mpz_set_ui\(mpq_denref\(\*rop\), 1\)",r"mpq_set\(b, base\)",
                      r"pexp = llabs\(exp_si\)",r"while \(pexp != 0\)",r"if \(pexp & 1\)",
                      r"mpq_mul\(\*rop, \*rop, b\)",r"pexp -= 1",r"mpq_mul\(b, b, b\)",
                      r"pexp >>= 1",r"if \(exp_si < 0\)",r"mpq_inv\(\*rop, \*rop\)"],
        "round_down":[r"mpz_fdiv_q\(\*rop, mpq_numref\(op\), mpq_denref\(op\)\)"],
        "get_slice_int":[r"mpz_set_ui\(\*rop->bits, 0ul\)",r"i = 0; i < len; i\+\+",
                         r"mpz_tstbit\(n, i \+ start\)\) mpz_setbit\(\*rop->bits, i\)"],
        "update_lbits":[r"if \(bit == UINT64_C\(0\)\)",r"mpz_clrbit\(\*rop->bits, n\)",
                        r"mpz_setbit\(\*rop->bits, n\)"],
        "to_real":[r"mpq_set_z\(\*rop, op\)",r"mpq_canonicalize\(\*rop\)"],
        "pow2":[r"mpz_init_set_ui\(base, 2ul\)",r"mpz_pow_ui\(\*rop, base, exp_ui\)"],
        "gt_real":[r"mpq_cmp\(op1, op2\) > 0"],
        "EQUAL(real)":[r"mpq_cmp\(op1, op2\) == 0"],
        "neg_real":[r"mpq_neg\(\*rop, op\)"],
        "CONVERT_OF(real, sail_string)":[r"gmp_sscanf",r"mpz_ui_pow_ui",r"mpq_canonicalize",
                                         r"mpq_add\(\*rop, \*rop, sail_lib_tmp_real\)"]}
    for name,op in (("mult","mul"),("add","add"),("sub","sub")):
        routines[name+"_real"] = [rf"mpq_{op}\(\*rop, op1, op2\)"]
    hashes = {}
    for name,patterns in routines.items():
        start = text.index(" "+name+"(")
        body = text[start:text.index("\n}",start)+2]
        sequence(body,*patterns)
        hashes[name] = digest(body.encode())
    return hashes


def controls(s,c,rt):
    bad = [
        ("FPUnpackBase__1","INT64_C(-14)","INT64_C(-13)"),
        ("FPUnpackBase__1","64 - 52","64 - 51"),
        ("FPUnpackBase__1","INT64_C(1000000)","INT64_C(100)"),
        ("FPUnpackBase__1","z_get_FPCRType_FZ16","z_get_FPCRType_FZ"),
        ("FPToFixed","gt_real(zerror","lt_real(zerror"),
        ("FPToFixed","zFPRounding_POSINF !=","zFPRounding_NEGINF !="),
        ("FPToFixed","zFPExc_Inexact","zFPExc_InvalidOp"),
        ("FPToFixed","zFPType_QNaN","zFPType_SNaN"),
        ("SignedSatQ","gt(zi,","lt(zi,"),
        ("UnsignedSatQ","zsaturated = true","zsaturated = false"),
        ("FPProcessException","INT64_C(8)","INT64_C(9)"),
        ("AArch64_FPTrappedException","INT64_C(7)","INT64_C(6)"),
        ("FPUnpackBase","zisbfloat16 = false","zisbfloat16 = true"),
        ("runtime","mpz_fdiv_q(*rop, mpq_numref(op)","mpz_tdiv_q(*rop, mpq_numref(op)"),
        ("runtime","pexp >>= 1","pexp >>= 2"),
        ("runtime","mpz_tstbit(n, i + start)","mpz_tstbit(n, i)"),
        ("source","value_name * 2.0 ^ fbits","value_name + 2.0 ^ fbits")]
    for name,before,after in bad:
        body = rt if name=="runtime" else s["FPToFixed"] if name=="source" else c[name]
        changed = body.replace(before,after,1)
        check(changed!=body,"mutation missed "+before)
        try:
            if name=="runtime":
                runtime(changed)
            elif name=="source":
                rounding(changed,c["FPToFixed"])
            elif name in ("FPProcessException","AArch64_FPTrappedException"):
                exceptions(s,{**c,name:changed})
            elif name=="FPToFixed":
                rounding(s[name],changed)
            elif name=="FPUnpackBase__1":
                unpack(s[name],changed)
            elif name=="FPUnpackBase":
                dispatch(s,{**c,name:changed})
            else:
                saturation(s[name],changed,name.startswith("U"))
        except ValueError:
            continue
        raise ValueError("accepted mutation "+before)
    return bad


def read_sources(inputs,model,spans,rt):
    raw = inputs["v8_base"]
    s = {k:function(raw,k) for k in BODIES}
    c = {k:model[spans["z"+k]].decode() for k in s}
    dispatch(s,c)
    controls_map = {"FIZ":0,"AH":1,"FZ16":19,"FZ":24,"AHP":26}
    cursor = raw.index("bitfield FPCRType : bits(64)")
    bitfield = raw[cursor:raw.index("\n  }",cursor)]
    helpers = {}
    for field,i in controls_map.items():
        getter = "z_get_FPCRType_"+field
        body = model[spans[getter]]
        check(f"{field} : {i}," in bitfield and
              f">> INT64_C({i})));".encode() in body,"FPCR getter "+field)
        helpers[getter] = digest(body)
    for name in ("GetAccumulatedFPExceptions","IsASEInstruction"):
        check("return(__UNKNOWN_" in function(inputs["stubs"],name),"different choice site")
    for option in ("vector instructions set TFV to 1","Support trapping of floating-point exceptions"):
        check('x == "'+option+'" then {\n        return(true)' in inputs["impdefs"],"different trap setting")
    for name,expr in (("integer_subrange","get_slice_int(hi - lo + 1, i, lo)"),
                      ("integer_access","(integer_subrange(i, n, n))[0]")):
        check(expr in inputs["prelude"],"integer helper")
        helpers[name] = digest(model[spans["z"+name]])
    sequence(model[spans["zinteger_subrange"]].decode(),r"sub_int\(&\w+, zhi, zlo\)",
             r"INT64_C\(1\)",r"add_int\(",r"get_slice_int\(.*zi, zlo\)")
    sequence(model[spans["zinteger_access"]].decode(),r"zinteger_subrange\(&\w+, zi, zn, zn\)",
             r"UINT64_C\(1\) & .* >> INT64_C\(0\)")
    rt = rt.decode()
    return dict(bodies={k:[digest(s[k].encode()),digest(c[k].encode())] for k in s},fpcr=controls_map,
                helpers=helpers,runtime=runtime(rt),unpack=unpack(s["FPUnpackBase__1"],c["FPUnpackBase__1"]),
                conversion=rounding(s["FPToFixed"],c["FPToFixed"]),trap=exceptions(s,c),
                signed=saturation(s["SignedSatQ"],c["SignedSatQ"],False),
                unsigned=saturation(s["UnsignedSatQ"],c["UnsignedSatQ"],True),
                controls=controls(s,c,rt))

