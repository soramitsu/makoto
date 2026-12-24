"""Recover local operand expressions from the pinned Sail and generated C.

This fragment keeps ordered alternatives and reads. It deliberately does
not interpret guards, reachability, runtime library operations or callee
bodies. The companion execution_operands.py binds these expressions to
the execution slots and exercises same-carrier permutations.
"""
from collections import defaultdict
from dataclasses import dataclass
import re

import execution_formals as abi

check, encode = abi.check, abi.encode
SIMPLE = re.compile(r"[a-zA-Z_]\w*")
ALIAS = re.compile(r"(z\w+)shadowz3\d+")
TEMP = abi.TEMP
LITERAL = re.compile(r"(?:-?[0-9]+|0b[01]+)")
ASSIGN = re.compile(r"(?:let '?|)(\w+)(?: : [^=]+)? = (.+)")
BINARY = {" | ":"or"," & ":"and"," == ":"eq"," != ":"ne"," - ":"sub"," + ":"add",
          " * ":"mul"," << ":"shl",
          " @ ":"concat"}
HELPER = {"UInt":"unsigned", "SInt":"signed", "MOD":"mod", "DIV":"div",
          "LowestSetBit":"lowest", "HighestSetBit":"highest", "Replicate":"repeat",
          "asl_Int":"asl", "DecodeImmShift":"shift_tuple",
          "SignExtend":"sign_extend", "ZeroExtend":"zero_extend",
          "not_bool":"not", "FPDecodeRounding":"rounding", "FPRoundingMode":"round_mode",
          "DecodeRegShift":"reg_shift", "DecodeRegExtend":"reg_extend",
          "A32ExpandImm":"a32_imm", "T32ExpandImm":"t32_imm","DecodeShift":"decode_shift",
          "AdvSIMDExpandImm":"simd_imm","LSL":"lsl","A32ExpandImm_C":"a32_carry",
          "T32ExpandImm_C":"t32_carry","FPDecodeRM":"fp_rm","not_vec":"not_vec",
          "VFPExpandImm":"vfp_imm","EOR":"xor","DecodeBitMasks":"bitmasks",
          "FPPointFive":"half","FPOne":"one","FPTwo":"two","Zeros":"zeros"}
UNARY = {"not":"not", "zFPDecodeRounding":"rounding", "zFPRoundingMode":"round_mode",
         "zDecodeRegShift":"reg_shift", "zDecodeRegExtend":"reg_extend",
         "zA32ExpandImm":"a32_imm","zT32ExpandImm":"t32_imm","zDecodeShift":"decode_shift",
         "zFPDecodeRM":"fp_rm"}
UNIT = {"InITBlock":"in_it","FPCR_read":"fpcr","FPSCR_read":"fpscr"}
OUT = {"ediv_int":"div", "zfdiv_int":"div", "emod_int":"mod",
       "sail_unsigned":"unsigned", "sail_signed":"signed", "add_int":"add",
       "sub_int":"sub", "mult_int":"mul", "shl_int":"shl", "z_shl_int_general":"shl",
       "zHighestSetBit":"highest", "zLowestSetBit":"lowest", "zasl_Int":"asl",
       "zDecodeImmShift":"shift_tuple", "replicate_bits":"repeat", "vector_subrange_lbits":"slice",
       "sign_extend":"sign_extend", "zero_extend":"zero_extend", "shiftl":"lsl",
       "add_bits_int":"add_bits", "zDecodeBitMasks":"bitmasks", "zZeros":"zeros",
       "UNDEFINED(lbits)":"undefined_bits"}
DECL = re.compile(r"((?:enum|struct) z\w+|unit|int64_t|uint64_t|sail_int|bool|sbits|lbits) (z\w+);")
WRITE = re.compile(r"(?<![\w.])(\w+(?:\([\w, ]+\))?)\(&(z\w+), (.*?)\);"
                   r"|(?<![\w.])(z\w+(?:\.ztup\d+)?) = ([^;]+);")


def split_level(text, token):
    depth, first = 0, 0
    pieces = []
    for i, char in enumerate(text):
        if char in "([":
            depth += 1
        elif char in ")]":
            depth -= 1
            check(depth >= 0, "unbalanced delimiter")
        elif depth == 0 and text.startswith(token, i):
            pieces.append(text[first:i])
            first = i+len(token)
    check(depth == 0, "unterminated expression")
    return pieces+[text[first:]]


def parse_sail(text):
    """The expression grammar here is limited to anonymous execution arguments."""
    if text == "undefined" or text == "__UNKNOWN_integer()":
        return ("undefined",)
    if text == "negate(1)":
        return ("lit","-1")
    if text == "PSTATE.C":
        return ("carry",)
    if text == "Rt + 1":
        return ("add_bits",("id","Rt"),("lit","1"))
    if text == "'t":
        return ("id","t")
    if text == "[registers[n]]":
        return ("dynamic_bit",("id","registers"),("id","n"))
    if text.startswith("first "):
        return ("first",parse_sail(text[6:]))
    if text.startswith("second "):
        return ("second",parse_sail(text[7:]))
    if m := re.fullmatch(r"DIV\((\d+), ([1-9]\d*)\)",text):
        return ("lit",str(int(m[1])//int(m[2])))
    if m := re.fullmatch(r"Zeros\((\d+)\)",text):
        return ("bits_zero",int(m[1]))
    if m := re.fullmatch(r"0b(0000(?:0000)*)",text):
        return ("bits_zero",len(m[1]))
    if text == "(8 << 3)":
        return ("lit","64")
    if text in ("true","false"):
        return ("bool",text)
    if text.endswith("()") and text[:-2] in UNIT:
        return (UNIT[text[:-2]],)
    if match := re.fullmatch(r"if ([^;]+?) then (.+?) else (.+)", text):
        return ("writes",parse_sail(match[2]),parse_sail(match[3]))
    for token,op in BINARY.items():
        parts = split_level(text,token)
        if len(parts) > 1:
            check(len(parts) == 2, "ambiguous infix")
            return (op,*map(parse_sail,parts))
    if text.startswith("(") and text.endswith(")"):
        return parse_sail(text[1:-1])
    if SIMPLE.fullmatch(text):
        return ("id",text)
    if LITERAL.fullmatch(text):
        return ("lit",text)
    if m := re.fullmatch(r"\[(\w+)\[(\d+)\]\]",text):
        return ("bit",("id",m[1]),int(m[2]))
    if m := re.fullmatch(r"(\w+)\[(.+) \.\. (.+)\]",text):
        return ("slice",("id",m[1]),parse_sail(m[2]),parse_sail(m[3]))
    m = re.fullmatch(r"(\w+)\((.*)\)",text)
    check(m and m[1] in HELPER, "unrecognized Sail expression "+text)
    return (HELPER[m[1]],*map(parse_sail,split_level(m[2],", ")))


def history(values):
    flat = []
    for value in values:
        flat.extend(value[1:] if value[0] == "writes" else (value,))
    check(flat, "missing assignments")
    return ("writes",*flat) if len(flat) > 1 else flat[0]


def simplify(text):
    """Join wrapped source lines and retain explicit alternatives in lexical order."""
    text = re.sub(r"(\blet 'esize = )if \(match immh \{\s+"
                  r"\[bitone, _, _, _\] => true,\s+_ => false\s+\}\) : bool then\s+"
                  r"(\d+)\s+else\s+if \(match immh \{\s+"
                  r"\[bitzero, bitone, _, _\] => true,\s+_ => false\s+\}\) : bool then\s+"
                  r"(\d+)\s+else\s+(\d+);",
                  r"\1\2;"+"\n"+"esize = "+r"\3;"+"\n"+"esize = "+r"\4;",text)
    text = re.sub(r"\{\s+assert\(constraint\('esize in \{16, 32, 64\}\)\);\s+"
                  r"(FP(?:PointFive|One|Two)\(0b0, esize\))\s+\}",r"\1",text)
    text = re.sub(r"(?:\n +| )else\n +", " else ",text)
    return text.replace("regs : {'regs, 'regs == 1. int('regs)} = 1;", "regs : int = 1;")


class Sail:
    def __init__(self, text):
        self.text = text
        self.widths = {}
        for name, bits in re.findall(r"^ +(?:let )?(\w+) : bits\((\d+)\) = ",text,re.M):
            if name in ("tsize","imm16","imm64","Rmhi","Rm","I1","I2","imm","imm5",
                        "S10","registers"):
                self.widths[encode(name)] = int(bits)
        self.initial = dict(re.findall(r"^ +(\w+) : (\w+(?:\('?\w+\))?) = undefined;",text,re.M))
        self.bindings = defaultdict(list)
        self.copies = defaultdict(list)
        self.first = {}
        self.calls = []
        source = simplify(text)
        for fn in re.findall(r"let \(__tup_0 : bits\((?:'datasize|'esize|64)\), _\) =\s+"
                             r"(DecodeBitMasks\(.+\))\s+in",text):
            self.bindings["__tup_0"].append(fn)
        for n,line in enumerate(source.splitlines()):
            line = line.strip().removesuffix(";")
            if line.startswith("execute_"):
                self.calls.append(n)
            if m := re.fullmatch(r"let \(_, __tup_1 : int\) = (DecodeImmShift\(.+\)) in",line):
                self.bindings["__tup_1"].append(m[1])
            elif m := re.fullmatch(r"\(shift_t, shift_n\) = (.+)",line):
                name, rhs = "shift_n", m[1]
                if pair := re.fullmatch(r"\(SRType_LSL, (.+)\)",rhs):
                    rhs = pair[1]
                    self.bindings["shift_t"].append("SRType_LSL")
                else:
                    self.bindings["shift_t"].append("first "+rhs)
                self.bindings[name].append(rhs)
            elif m := re.fullmatch(r"\(imm32, carry\) = ([AT]32ExpandImm_C\(.+\))",line):
                self.bindings["imm32"].append("first "+m[1])
                self.bindings["carry"].append("second "+m[1])
            elif m := re.fullmatch(r"\(wmask, tmask\) = (DecodeBitMasks\(.+\))",line):
                self.bindings["wmask"].append("first "+m[1])
                self.bindings["tmask"].append("second "+m[1])
            elif m := ASSIGN.fullmatch(line):
                name, rhs = m.groups()
                if name == rhs and line.startswith("let "):
                    self.copies[name].append(n)
                else:
                    self.bindings[name].append(rhs)
                    self.first.setdefault(name,n)

    def expression(self, name):
        check(name in self.bindings, "missing source binding "+name)
        rows = []
        for text in self.bindings[name]:
            if text == "__tup_1":
                check(len(self.bindings["__tup_1"]) == 1, "ambiguous tuple")
                text = self.bindings["__tup_1"][0]
            if text == "__tup_0":
                check(len(self.bindings["__tup_0"]) == 1, "ambiguous tuple")
                text = "first "+self.bindings["__tup_0"][0]
            tree = parse_sail(text)
            if tree == ("undefined",):
                ty = self.initial.get(name,"int")
                if ty == "bool":
                    tree = ("bool","false")
                elif m := re.fullmatch(r"bits\((\d+)\)",ty):
                    tree = ("bits_zero",int(m[1])) if int(m[1]) > 1 else ("lit","0b0")
                elif m := re.fullmatch(r"bits\('(\w+)\)",ty):
                    tree = ("undefined_bits",("id",m[1]))
                elif ty != "int":
                    tree = ("undefined_enum",encode("undefined_"+ty))
            if tree[0] == "shift_tuple":
                tree = ("second",tree)
            rows.append(tree)
        return history(rows)


@dataclass(frozen=True)
class Write:
    line: int
    operation: str
    operands: str


def base_name(name):
    m = ALIAS.fullmatch(name)
    return m[1] if m else name


class Target:
    def __init__(self,text,widths):
        self.text, self.widths = text, widths
        self.rows = defaultdict(list)
        self.refresh = defaultdict(list)
        self.declared = defaultdict(list)
        self.calls = []
        self.visited = set()
        self.lines = text.splitlines()
        for n,line in enumerate(self.lines):
            if "zexecute_" in line:
                self.calls.append(n)
                continue
            if m := DECL.fullmatch(line.strip()):
                self.declared[m[2]].append((n,m[1]))
            if m := re.fullmatch(r"RECREATE\((\w+)\)\(&(z\w+)\);",line.strip()):
                self.refresh[m[2]].append((n,m[1]))
            for m in WRITE.finditer(line):
                if m[1]:
                    self.rows[m[2]].append(Write(n,m[1],m[3]))
                else:
                    self.rows[m[4]].append(Write(n,"=",m[5]))

    def require_before(self,key,line):
        self.visited.add(key)
        rows = self.rows.get(key,[])
        check(rows and rows[-1].line < line,"unordered or missing writes "+key)
        if key.startswith("zghz3") and "." not in key:
            marks = self.refresh.get(key,[])
            if self.declared.get(key) == [(rows[0].line-1,"struct zFPCRType")]:
                check(not marks and len(rows) == 1 and rows[0].operands in
                      ("zFPCR_read(UNIT)","zFPSCR_read(UNIT)"),
                      "unexpected FPCR operand")
                return rows
            check(len(marks) == 1 and marks[0][0] < rows[0].line,
                  "missing or repeated scratch initialization "+key)
        return rows

    def tree(self,key,line,trail=()):
        if key in trail:
            check(key == trail[-1], "cyclic operand dependency")
            return ("self",)
        rows = self.require_before(key,line)
        path = (*trail,key)
        if len(rows) == 2:
            first, second = rows
            left = self.lines[first.line].strip()
            right = self.lines[second.line].strip()
            if first.line == second.line:
                m = re.fullmatch(r"if \((z\w+)\) \{  "+key+r" = [^;]+;  \} else \{  "+
                                 key+r" = [^;]+;  \}",left)
                if m and second.operands == "false":
                    return ("and",self.read(m[1],first.line,path),self.write(first,path))
                if m and first.operands == "true":
                    return ("or",self.read(m[1],first.line,path),self.write(second,path))
            if first.operands == "true":
                m = re.fullmatch(r"if \((z\w+)\) \{  "+key+r" = true;  \} else \{",left)
                if m:
                    guard = self.read(m[1],first.line,path)
                    return ("or",guard,self.write(second,path))
            if right == "} else {  "+key+" = false;  }":
                level = right.count("}")-right.count("{")
                for i in range(second.line-1,-1,-1):
                    raw = self.lines[i]
                    level += raw.count("}")-raw.count("{")
                    if level == 0:
                        m = re.fullmatch(r"if \((z\w+)\) \{",raw.strip())
                        if m and i < first.line:
                            return ("and",self.read(m[1],i,path),self.write(first,path))
                        break
        if (len(rows) == 2 and rows[0].operands == "UINT64_C(0b0)" and
                rows[1].operation == "=" and rows[1].operands.startswith("update_fbits(")):
            m = re.fullmatch(r"update_fbits\((z\w+), INT64_C\(0\), (z\w+)\)",rows[1].operands)
            check(m and key == m[1], "single-bit packing")
            return self.read(m[2],rows[1].line,path)
        return history([self.write(row,path) for row in rows])

    def read(self,raw,line,path):
        if raw == path[-1]:
            return ("self",)
        if TEMP.fullmatch(raw) or raw in ("ztup__1","ztup__0"):
            return self.tree(raw,line,path)
        if raw == "zPSTATE.zC":
            return ("carry",)
        if m := re.fullmatch(r"(z\w+)\.ztup0",raw):
            if raw in self.rows:
                return self.tree(raw,line,path)
            return ("first",self.tree(m[1],line,path))
        if m := re.fullmatch(r"(z\w+)\.ztup1",raw):
            if raw in self.rows:
                first = self.rows.get(m[1]+".ztup0")
                check(first and len(first) == 1,"missing first tuple component")
                return self.tree(raw,line,path)
            return ("second",self.tree(m[1],line,path))
        if m := re.fullmatch(r"UINT64_C\(0b(00000|0000(?:0000)*)\)",raw):
            return ("bits_zero",len(m[1]))
        if m := re.fullmatch(r"U?INT64_C\((-?\d+|0b[01]+)\)",raw):
            return ("lit",m[1])
        if m := re.fullmatch(r"UINT64_C\(0x(0+)\)",raw):
            return ("bits_zero",4*len(m[1]))
        if m := re.fullmatch(r"(zundefined_\w+)\(UNIT\)",raw):
            return ("undefined_enum",m[1])
        if raw in ("true","false"):
            return ("bool",raw)
        if SIMPLE.fullmatch(raw):
            check(raw.startswith("z"), "unexpected identifier")
            return ("id",base_name(raw))
        if m := re.fullmatch(r"\((z\w+) \+ ([^;]+)\)",raw):
            return ("add",self.read(m[1],line,path),self.read(m[2],line,path))
        if m := re.fullmatch(r"\((z\w+) \^ (z\w+)\)",raw):
            return ("xor",self.read(m[1],line,path),self.read(m[2],line,path))
        if m := re.fullmatch(r"\((z\w+|UINT64_C\(0b[01]+\)|UINT64_C\(0x0+\)) << (\d+)\) \| (.+)",raw):
            left, right = (self.read(m[i],line,path) for i in (1,3))
            check(self.bits(right) == int(m[2]),"incorrect concatenation")
            return ("concat",left,right)
        if m := re.fullmatch(r"\((z\w+) (==|!=) (.+)\)",raw):
            return ("eq" if m[2] == "==" else "ne",self.read(m[1],line,path),
                    self.read(m[3],line,path))
        if m := re.fullmatch(r"\(UINT64_C\(1\) & \((z\w+) >> INT64_C\((\d+)\)\)\)",raw):
            base = self.read(m[1],line,path)
            check(int(m[2]) < self.bits(base),"bit out of range")
            return ("bit",base,int(m[2]))
        if m := re.fullmatch(r"\(UINT64_C\(1\) & \((z\w+) >> (z\w+)\)\)",raw):
            return ("dynamic_bit",self.read(m[1],line,path),self.read(m[2],line,path))
        if m := re.fullmatch(r"\(~\((z\w+)\) & UINT64_C\(0b1\)\)",raw):
            value = self.read(m[1],line,path)
            check(self.bits(value) == 1, "not_vec width")
            return ("not_vec",value)
        if m := re.fullmatch(r"\(safe_rshift\(UINT64_MAX, 64 - (\d+)\) & "
                             r"\((z\w+) >> INT64_C\((\d+)\)\)\)",raw):
            low, high = int(m[3]),int(m[3])+int(m[1])-1
            base = self.read(m[2],line,path)
            check(low <= high < self.bits(base),"slice out of range")
            return ("slice",base,("lit",str(high)),("lit",str(low)))
        if m := re.fullmatch(r"CONVERT_OF\(mach_int, sail_int\)\((z\w+)\)",raw):
            return self.read(m[1],line,path)
        if m := re.fullmatch(r"CONVERT_OF\((?:sbits, lbits|fbits, (?:lbits|sbits))\)"
                             r"\((z\w+(?:\.ztup[01])?), true\)",raw):
            return self.read(m[1],line,path)
        if m := re.fullmatch(r"shl_mach_int\((INT64_C\(\d+\)), (z\w+)\)",raw):
            return ("shl",self.read(m[1],line,path),self.read(m[2],line,path))
        if m := re.fullmatch(r"(?:zneq_int|zneq_anyzIEMemOpz5zK)\((z\w+), (z\w+)\)",raw):
            return ("ne",self.read(m[1],line,path),self.read(m[2],line,path))
        if m := re.fullmatch(r"zAdvSIMDExpandImm\((.+)\)",raw):
            return ("simd_imm",*(self.read(x,line,path) for x in split_level(m[1],", ")))
        if m := re.fullmatch(r"zVFPExpandImm\((.+)\)",raw):
            return ("vfp_imm",*(self.read(x,line,path) for x in split_level(m[1],", ")))
        if m := re.fullmatch(r"z(FPPointFive|FPOne|FPTwo)\((.+)\)",raw):
            return (HELPER[m[1]],*(self.read(x,line,path) for x in split_level(m[2],", ")))
        if m := re.fullmatch(r"z([AT]32ExpandImm_C)\((z\w+), (z\w+)\)",raw):
            return (HELPER[m[1]],self.read(m[2],line,path),self.read(m[3],line,path))
        if m := re.fullmatch(r"(\w+)\((\w+)\)",raw):
            if m[1] in UNARY:
                return (UNARY[m[1]],self.read(m[2],line,path))
            if m[1].startswith("z") and m[1][1:] in UNIT and m[2] == "UNIT":
                return (UNIT[m[1][1:]],)
        raise ValueError("unknown operand expression "+raw)

    def bits(self,term):
        if term[0] == "id":
            check(term[1] in self.widths,"undeclared bit source "+term[1])
            return self.widths[term[1]]
        if term[0] == "concat":
            return self.bits(term[1])+self.bits(term[2])
        if term[0] in ("bit","not_vec"):
            return 1
        if term[0] in ("xor","add_bits"):
            return self.bits(term[1])
        if term[0] == "bits_zero":
            return term[1]
        if term[0] in ("sign_extend","zero_extend") and term[2][0] == "lit":
            return int(term[2][1])
        if term[0] == "slice":
            return int(term[2][1])-int(term[3][1])+1
        check(term[0] == "lit" and term[1].startswith("0b"), "unknown packed width")
        return len(term[1])-2

    def write(self,stmt,path):
        raw, fn, line = stmt.operands,stmt.operation,stmt.line
        if fn in ("=","CONVERT_OF(sail_int, mach_int)","COPY(sail_int)","z__id"):
            return self.read(raw,line,path)
        if fn == "CONVERT_OF(lbits, sbits)":
            check(raw.endswith(", true"), "sbits order")
            return self.read(raw[:-6],line,path)
        if fn == "CONVERT_OF(lbits, fbits)":
            m = re.fullmatch(r"(z\w+), UINT64_C\((\d+)\) , true",raw)
            check(m,"fbits layout")
            term = self.read(m[1],line,path)
            check(self.bits(term) == int(m[2]),"incorrect bit width")
            return term
        check(fn in OUT,"unknown operand operation "+fn)
        return (OUT[fn],*(self.read(x,line,path) for x in split_level(raw,", ")))


def match(sail,expected,actual,trail):
    """A generated named local stops expansion. An anonymous local must match its tree."""
    if expected[0] == "id":
        name = expected[1]
        if actual == ("id",encode(name)) or (actual == ("self",) and trail[-1] == name):
            return
        check(name not in trail,"cyclic source binding")
        match(sail,sail.expression(name),actual,(*trail,name))
    elif expected == ("undefined",):
        check(actual == ("lit","0"),"different undefined choice")
    elif expected[0] in ("lit","bool"):
        check(expected == actual, "different literal")
    else:
        check(expected[0] == actual[0] and len(expected) == len(actual),
              "different operand operation "+str(expected[0])+" vs "+str(actual[0]))
        for a,b in zip(expected[1:],actual[1:],strict=True):
            if isinstance(a,tuple):
                match(sail,a,b,trail)
            else:
                check(a == b,"different bit offset")


def cast(target,y,line):
    """Unwrap the ABI carrier only, before reading any producer expression."""
    rows = target.require_before(y,line)
    check(len(rows) == 1, "repeated argument write")
    row = rows[0]
    if row.operation == "CONVERT_OF(sail_int, mach_int)" and SIMPLE.fullmatch(row.operands):
        return row.operands, row.line
    return y,line


def trace(sail,target,x,y,call):
    point = target.calls[call]
    base,limit = cast(target,y,point)
    if base != y:
        check(base_name(base) == encode(x),"different cast source")
    source = sail.expression(x)
    actual = target.tree(base,limit)
    if actual == ("id",encode(x)) and ALIAS.fullmatch(base):
        actual = target.tree(encode(x),target.rows[base][0].line)
    match(sail,source,actual,(x,))
    return source,actual


def unique_write(target,name,limit,op):
    rows = target.require_before(name,limit)
    check(len(rows) == 1 and rows[0].operation == op,"expected "+op+" assignment")
    return rows[0]


def undefined_pair(sail,target,pair,call):
    """Track identity by both declaration order and later explicit copy order.

    Values alone would accept both permutations. No numeric suffix of any
    C temporary is used as evidence of its origin.
    """
    declared, copied = {}, {}
    for x,y in pair.items():
        check(sail.bindings[x] == ["undefined"] and len(sail.copies[x]) == 1,
              "unexpected undefined history")
        copy = unique_write(target,y,target.calls[call],"COPY(sail_int)")
        origin = unique_write(target,copy.operands,copy.line,"CONVERT_OF(sail_int, mach_int)")
        check(origin.operands == "INT64_C(0)","different undefined initializer")
        check(origin.line not in declared and copy.line not in copied,"aliased undefined copies")
        declared[origin.line] = copied[copy.line] = x
    check([declared[i] for i in sorted(declared)] == sorted(pair,key=sail.first.get),
          "undefined origin order")
    check([copied[i] for i in sorted(copied)] == sorted(pair,key=sail.copies.get),
          "undefined copy order")
    check(max(declared) < min(copied),"interleaved undefined copies")


def alias_pair(sail,target,pair,call):
    """The second Sail binding aliases the first. Trace its extra C copy."""
    check(sail.bindings["datasize"] == ["esize"] and
          sail.first["esize"] < sail.first["datasize"],"unexpected alias")
    raw = {}
    for x,y in pair.items():
        stmt = unique_write(target,y,target.calls[call],"=")
        m = re.fullmatch(r"CONVERT_OF\(mach_int, sail_int\)\((zghz3\d+)\)",stmt.operands)
        check(m,"unexpected alias cast")
        raw[x] = m[1],stmt.line
    alias = unique_write(target,*raw["datasize"],"COPY(sail_int)")
    check(alias.operands == raw["esize"][0],"incorrect alias source")
    unique_write(target,raw["esize"][0],alias.line,"COPY(sail_int)")


def origins(sail,target,pair,call):
    if set(pair) in ({"m","shift_n"},{"elements","regs"}) and all(
            sail.bindings[x] == ["undefined"] for x in pair):
        undefined_pair(sail,target,pair,call)
        return "undefined_identity"
    if set(pair) == {"datasize","esize"}:
        alias_pair(sail,target,pair,call)
        return "alias_identity"
    return "expression"


def named_binding(sail,target,x,y,call,inputs):
    if y in inputs:
        check(y == encode(x) and x not in sail.first and y not in target.rows,
              "overwritten entry argument")
        return "entry"
    check(base_name(y) == encode(x) and x in sail.first and sail.first[x] < sail.calls[call],
          "source binder position")
    limit = target.calls[call]
    name = y
    depth = 0
    while ALIAS.fullmatch(name):
        row = unique_write(target,name,limit,"=")
        check(base_name(row.operands) == encode(x),"different shadow")
        name, limit = row.operands,row.line
        depth += 1
    if depth:
        check(depth == len(sail.copies[x]) and max(sail.copies[x]) < sail.calls[call],
              "different shadow depth")
    check(target.require_before(name,limit),"missing named writer")
    return "shadow" if depth else "name"


def named_tree(sail,target,x,y,call):
    original = encode(x)
    expected = sail.expression(x)
    actual = target.tree(original,target.calls[call])
    match(sail,expected,actual,(x,))
    return expected,actual
