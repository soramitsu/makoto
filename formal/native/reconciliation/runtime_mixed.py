"""Cases, observations and controls for the multiple-precision runtime helpers.

The oracle below computes the Sail result of each helper with Python integers. It shares no
code with the C runtime or the Lean definitions. runtime_replay_packet.py seals the results.
"""
import os
from pathlib import Path
import random
import re
import subprocess

import runtime_repair as repair
import semantics_choices as choices
from execution_dimensions import check, read
from operand_proofs import digest

HERE = Path(__file__).resolve().parent
MODULES = ("RuntimeMixedModel","RuntimeMixedProof","RuntimeMixedGuards","RuntimeMixedMore")
SEED = 20261222
CASES = 2000
WORDS = 16000
WIDTHS = (0,1,2,7,8,31,32,33,63,64,65,100,127,128,129,200,256,511)
TOP = 1<<64


def conversion(b,a):
    return f"CONVERT_OF({b}, {a})"


# Lean definition: (C name, result cells the theorem allows, C precondition, shared result cell)
SAME = "rop->bits == op1.bits || rop->bits == op2.bits"
ONE = "rop->bits == op.bits"
RANGE = "fits(n_mpz) && fits(m_mpz) && mpz_cmp(m_mpz, n_mpz) <= 0 && mpz_cmp_ui(n_mpz, op.len) < 0"
HELPERS = {
    "sailIntGetUi":("sail_int_get_ui","","fits(op)","false"),
    "machOfInt":(conversion("mach_int","sail_int"),"","mpz_fits_slong_p(op)","false"),
    "intOfMach":(conversion("sail_int","mach_int"),"012","true","false"),
    "fbitsOfLbits":(conversion("fbits","lbits"),"","canon(op) && op.len <= 64","false"),
    "sbitsOfLbits":(conversion("sbits","lbits"),"","canon(op) && op.len <= 64","false"),
    "lbitsOfFbits":(conversion("lbits","fbits"),"012","len <= 64","false"),
    "lbitsOfSbits":(conversion("lbits","sbits"),"012","op.len <= 64","false"),
    "copyLbits":("COPY(lbits)","012","canon(op)",ONE),
    "sailUnsigned":("sail_unsigned","012","canon(op)","rop == op.bits"),
    "sailSigned":("sail_signed","012","canon(op)","rop == op.bits"),
    "lengthLbits":("length_lbits","012","canon(op)","rop == op.bits"),
    "addBits":("add_bits","012","canonical(op1, op2)",SAME),
    "subBits":("sub_bits","012","canonical(op1, op2)",SAME),
    "addBitsInt":("add_bits_int","012","canon(op1)","rop->bits == op1.bits"),
    "subBitsInt":("sub_bits_int","012","canon(op1)","rop->bits == op1.bits"),
    "andBits":("and_bits","012","canonical(op1, op2)",SAME),
    "orBits":("or_bits","012","canonical(op1, op2)",SAME),
    "xorBits":("xor_bits","012","canonical(op1, op2)",SAME),
    "notBits":("not_bits","012","canon(op)",ONE),
    "eqBits":("eq_bits","","canonical(op1, op2)","false"),
    "zeros":("zeros","012","fits(op)","false"),
    "zeroExtend":("zero_extend","012","canon(op) && fits(len) && op.len <= mpz_get_ui(len)",ONE),
    "signExtend":("sign_extend","012","canon(op) && fits(len) && op.len <= mpz_get_ui(len)",ONE),
    "truncate":("sail_truncate","012","canon(op) && fits(len) && mpz_get_ui(len) <= op.len",ONE),
    "append":("append","01","canon(op1) && canon(op2) && op1.len <= UINT64_MAX - op2.len && rop->bits != op2.bits",SAME),
    "append64":("append_64","1","canon(op) && rop->bits == op.bits && rop->len == op.len && op.len <= UINT64_MAX - 64",ONE),
    "access":("bitvector_access","","canon(op) && fits(n_mpz) && mpz_cmp_ui(n_mpz, op.len) < 0","false"),
    "updateLbits":("update_lbits","012","canon(op) && fits(n_mpz) && mpz_cmp_ui(n_mpz, op.len) < 0 && bit <= 1",ONE),
    "subrange":("vector_subrange_lbits","012","canon(op) && "+RANGE,ONE),
    "slice":("slice","02","canon(op) && fits(start_mpz) && fits(len_mpz) && rop->bits != op.bits && "
             "window(mpz_get_ui(start_mpz), mpz_get_ui(len_mpz), op.len)",ONE),
    "setSlice":("set_slice","01","canon(op) && canon(slice) && fits(start_mpz) && rop->bits != slice.bits && "
                "window(mpz_get_ui(start_mpz), slice.len, op.len)",ONE+" || rop->bits == slice.bits"),
    "updateSubrange":("vector_update_subrange_lbits","01","canon(op) && canon(slice) && "+RANGE+" && rop->bits != slice.bits && "
                      "slice.len == mpz_get_ui(n_mpz) - mpz_get_ui(m_mpz) + 1",ONE+" || rop->bits == slice.bits"),
    "shiftl":("shiftl","012","canon(op1) && fits(op2)","rop->bits == op1.bits"),
    "shiftr":("shiftr","012","canon(op1) && fits(op2)","rop->bits == op1.bits"),
    "neqBits":("neq_bits","","canonical(op1, op2)","false"),
    "undefinedLbits":("UNDEFINED(lbits)","012","fits(len)","false"),
    "arithShiftr":("arith_shiftr","02","canon(op1) && fits(op2) && rop->bits != op1.bits","rop->bits == op1.bits"),
    "replicateBits":("replicate_bits","02","canon(op1) && fits(op2) && mpz_cmp_ui(op2, 1ul << 31) < 0 && rop->bits != op1.bits && "
                     "(!mpz_sgn(op2) || op1.len <= UINT64_MAX / mpz_get_ui(op2))","rop->bits == op1.bits"),
    "getSliceInt":("get_slice_int","01","fits(len_mpz) && fits(start_mpz) && n != *rop->bits && "
                   "mpz_get_ui(start_mpz) <= UINT64_MAX - mpz_get_ui(len_mpz)","n == *rop->bits"),
    "setSliceInt":("set_slice_int","02","canon(slice) && fits(start_mpz) && rop != slice.bits && "
                   "mpz_get_ui(start_mpz) <= UINT64_MAX - slice.len","rop == slice.bits"),
}


def mask(w):
    return (1<<w)-1


def signed(v,w):
    return v-(1<<w) if w and v>>(w-1) else v


def oracle(case):
    """(length, scalar, value) of the result, from the Sail meaning of the helper."""
    f,_,word,_,la,lb,_,a,b,i,j = case
    def wrap(v,w=la):
        return w,0,v%(1<<w)
    if f=="sailIntGetUi": return None,i,None
    if f=="machOfInt": return None,i%TOP,None
    if f=="intOfMach": return None,0,signed(word,64)
    if f in ("fbitsOfLbits","sbitsOfLbits"): return None,a%TOP,None
    if f in ("lbitsOfFbits","lbitsOfSbits"): return wrap(word,lb)
    if f=="copyLbits": return wrap(a)
    if f=="sailUnsigned": return None,0,a
    if f=="sailSigned": return None,0,signed(a,la)
    if f=="lengthLbits": return None,0,la
    if f=="addBits": return wrap(a+b)
    if f=="subBits": return wrap(a-b)
    if f=="addBitsInt": return wrap(a+i)
    if f=="subBitsInt": return wrap(a-i)
    if f=="andBits": return wrap(a+b-(a|b))
    if f=="orBits": return wrap(a+b-(a&b))
    if f=="xorBits": return wrap((a|b)-(a&b))
    if f=="notBits": return wrap(mask(la)-a)
    if f=="eqBits": return None,int(a==b),None
    if f=="zeros": return i,0,0
    if f=="zeroExtend": return i,0,a
    if f=="signExtend": return i,0,signed(a,la)%(1<<i)
    if f=="truncate": return i,0,a%(1<<i)
    if f=="append": return la+lb,0,a*(1<<lb)+b
    if f=="append64": return la+64,0,a*TOP+word
    if f=="access": return None,(a//(1<<i))%2,None
    if f=="updateLbits": return wrap(a-(a//(1<<i))%2*(1<<i)+word*(1<<i))
    if f=="subrange": return i-j+1,0,(a//(1<<j))%(1<<(i-j+1))
    if f=="slice": return j,0,(a//(1<<i))%(1<<j)
    if f in ("setSlice","updateSubrange"):
        start = i if f=="setSlice" else j
        return wrap(a-(a//(1<<start))%(1<<lb)*(1<<start)+b*(1<<start))
    if f=="shiftl": return wrap(a*(1<<i)) if i<=la else (la,0,0)
    if f=="shiftr": return la,0,a//(1<<i) if i<=la else 0
    if f=="neqBits": return None,int(a!=b),None
    if f=="undefinedLbits": return i,0,0
    if f=="arithShiftr": return wrap(signed(a,la)>>i)
    if f=="replicateBits": return la*i,0,sum(a<<la*k for k in range(i))
    if f=="getSliceInt": return i,0,(b>>j)%(1<<i)
    if f=="setSliceInt": return None,0,j-((j>>i)%(1<<la)<<i)+(a<<i)
    raise ValueError(f)


def expected(case):
    """The complete output row. Only the result cell and its length may change."""
    f,alias,_,lr,la,lb,*cells = case
    length,scalar,value = oracle(case)
    if length is None:
        length = (lr,la,lb)[alias]
    if value is not None:
        cells[alias] = value
    return [length,scalar,*cells]


def vector(rng,w):
    choice = rng.randrange(8)
    full = mask(w)
    return ([0,full,min(1,full),(full+1)//2,full//3][choice] if choice<5 else rng.getrandbits(w) if w else 0)


def sample(rng,f):
    """One case inside the precondition of the theorem for f."""
    allowed = HELPERS[f][1]
    alias = int(rng.choice(allowed)) if allowed else 0
    la = rng.choice(WIDTHS)
    lb = la if f in ("addBits","subBits","andBits","orBits","xorBits","eqBits","neqBits") else rng.choice(WIDTHS)
    word = vector(rng,64)
    i,j = rng.getrandbits(80)-(1<<79),rng.getrandbits(80)-(1<<79)
    if f=="sailIntGetUi": i = vector(rng,64)
    if f=="machOfInt": i = signed(vector(rng,64),64)
    if f in ("fbitsOfLbits","sbitsOfLbits"): la = rng.randrange(65)
    if f in ("lbitsOfFbits","lbitsOfSbits"): lb = rng.randrange(65)
    if f in ("zeros","undefinedLbits"): i = vector(rng,64)
    if f in ("zeroExtend","signExtend"): i = la+rng.choice(WIDTHS)
    if f=="truncate": i = rng.randrange(la+1)
    if f in ("access","updateLbits","subrange","updateSubrange"):
        la = max(la,1)
        i = rng.randrange(la)
        word %= 2
    if f in ("subrange","updateSubrange"): j = rng.randrange(i+1)
    if f=="updateSubrange": lb = i-j+1
    if f=="slice":
        i = rng.randrange(la+1)
        j = rng.randrange(la-i+1)
    if f=="setSlice":
        lb = rng.randrange(la+1)
        i = rng.randrange(la-lb+1)
    if f in ("shiftl","shiftr","arithShiftr"): i = rng.choice((0,1,la,la+1,rng.randrange(la+2),rng.randrange(600)))
    if f=="replicateBits": i = rng.randrange(9)
    if f=="getSliceInt": i,j = rng.choice(WIDTHS),rng.randrange(260)
    if f=="setSliceInt": i = rng.randrange(300)
    a,b = vector(rng,la),vector(rng,lb)
    if f=="getSliceInt": b = rng.getrandbits(200)-(1<<199)
    if f in ("eqBits","neqBits") and rng.randrange(2):
        b = a if rng.randrange(2) or not la else a^(1<<rng.randrange(la))
    if f=="append64":
        alias = 1
    return [f,alias,word,rng.choice(WIDTHS),la,lb,rng.getrandbits(70)-(1<<69),a,b,i,j]


def valid():
    rng = random.Random(SEED)
    return [sample(rng,f) for f in HELPERS for _ in range(CASES)]


def raw():
    """Defined C behaviour outside the theorems: shared cells, negative or oversized values.

    These rows only compare compiled code with the Lean definitions. Sail gives them no meaning."""
    g = 0x1234
    rows = [["append",2,0,3,5,7,g,19,77,0,0],["append64",0,99,8,16,3,g,0xbeef,1,0,0],["append64",2,7,8,16,3,g,0xbeef,1,0,0],
            ["slice",1,0,3,9,5,g,0x155,3,2,4],["setSlice",2,0,3,9,5,g,0x155,21,2,4],
            ["updateSubrange",2,0,3,9,5,g,0x155,21,6,2],["lbitsOfFbits",0,99,3,9,65,g,1,1,0,0],
            ["fbitsOfLbits",0,0,3,100,5,g,(1<<99)+5,3,0,0],["updateLbits",0,2,3,9,5,g,0,3,2,4],
            ["updateLbits",0,1,3,9,5,g,0,3,12,4],["addBits",0,0,3,4,9,g,9,300,0,0],
            ["sailIntGetUi",0,0,3,4,9,g,9,3,-5,0],["sailIntGetUi",0,0,3,4,9,g,9,3,TOP+5,0],
            ["shiftl",0,0,3,4,9,g,9,3,-1,0],["shiftl",0,0,3,4,9,g,9,3,TOP+1,0],["shiftr",0,0,3,4,9,g,9,3,-1,0],
            ["arithShiftr",1,0,3,4,9,g,8,3,1,0],["arithShiftr",0,0,3,4,9,g,8,3,-1,0],["replicateBits",1,0,3,2,9,g,3,3,2,0]]
    for a in (-1,-2,-77,-(1<<70)-3,(1<<70)+6):
        for b in (-1,-6,12345,-(1<<65)):
            rows += [[f,0,0,3,40,40,g,a,b,0,0] for f in ("andBits","orBits","xorBits","addBits","subBits")]
        rows += [[f,0,1,3,40,40,g,a,5,2,1] for f in ("notBits","updateLbits","access","shiftl","shiftr","subrange",
                                                    "slice","fbitsOfLbits","truncate","signExtend"
                                                    )if f!="signExtend"]
        rows.append(["updateLbits",0,0,3,40,40,g,a,5,2,1])
        rows.append(["signExtend",0,1,3,40,40,g,a,5,45,1])
        rows.append(["sailSigned",0,1,3,40,40,g,a,5,45,1])
    return rows


def encode(rows):
    def number(v):
        return format(v,"x")
    return "".join(" ".join([r[0],str(r[1]),*map(number,r[2:])])+"\n" for r in rows).encode()


def decode(raw_output):
    return [[int(v,16) for v in line.split()] for line in raw_output.decode().splitlines()]


def execute(exe,rows):
    cp = subprocess.run([exe],input=encode(rows),capture_output=True,cwd=exe.parent,timeout=600)
    check(not cp.returncode and not cp.stderr,f"helper test exit {cp.returncode} {cp.stderr[:200]!r}")
    result = decode(cp.stdout)
    check(len(result)==len(rows) and all(len(r)==7 for r in result),"helper output rows")
    return cp.stdout,result


def failures(rows,result):
    bad = {}
    for case,seen in zip(rows,result,strict=True):
        if seen!=expected(case):
            bad.setdefault(case[0],[]).append(case)
    return bad


# A wrong runtime body, and the helpers whose cases must notice it.
WRONG = {
    "normalize one bit short":(b"  mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, rop->len);",
                               b"  mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, rop->len + 1);",
                               ["addBits","addBitsInt","shiftl","subBits","subBitsInt","subrange","truncate"]),
    "sign extension stops early":(b"i >= op.len; i--)",b"i > op.len; i--)",["signExtend"]),
    "subrange length":(b"  rop->len = n - (m - 1ul);",b"  rop->len = n - m;",["subrange"]),
    "append order":(b"  mpz_mul_2exp(*rop->bits, *op1.bits, op2.len);",b"  mpz_mul_2exp(*rop->bits, *op1.bits, op1.len);",["append"]),
    "conversion without mask":(b"  mpz_set_ui(*rop->bits, op & safe_rshift(UINT64_MAX, 64 - len));",
                               b"  mpz_set_ui(*rop->bits, op);",["lbitsOfFbits"]),
    "sign filled one bit high":(b"op1.len - shift_amt)",b"op1.len - shift_amt + 1)",["arithShiftr"]),
    "signed conversion":(b"  return mpz_get_si(op);",b"  return mpz_get_ui(op);",["machOfInt"]),
}


def native(root,gmp,obj,candidate,original,harness):
    """Compiled helpers against the oracle, wrong bodies, and the operand probe."""
    text = read(HERE/"runtime_mixed.c",1<<20)
    rows,extra = valid(),raw()
    exe = repair.link(root/"mixed",gmp,text,obj,candidate)
    stdout,result = execute(exe,rows)
    bad = failures(rows,result)
    check(not bad,"helper result differs from the oracle "+str({k:v[0] for k,v in bad.items()}))
    before = repair.link(root/"mixed-original",gmp,text,obj,original)
    check(execute(before,rows)[0]==stdout,"the two runtimes differ on a mixed helper")
    seen = execute(exe,extra)[0]
    check(execute(before,extra)[0]==seen,"the two runtimes differ outside the preconditions")
    wrong = {}
    for k,(old,new,names) in WRONG.items():
        changed = candidate|{"sail.c":candidate["sail.c"].replace(old,new)}
        check(changed!=candidate,"inactive wrong body "+k)
        exe = repair.link(root/("wrong-"+k.replace(" ","-")),gmp,text,obj,changed)
        bad = failures(rows,execute(exe,rows)[1])
        check(sorted(bad)==names,f"wrong body {k} noticed by {sorted(bad)}")
        wrong[k] = {n:len(v) for n,v in bad.items()}
    probe = read(HERE/"runtime_mixed_probe.c",1<<20).decode().replace(
        "MIXED_HELPERS(X) HELPERS","MIXED_HELPERS(X) "+" ".join(f"X({k})" for k in HELPERS))
    head = harness.split(choices.MAIN.split(b"REGS")[0])[0]
    program = head+probe.replace("REGS",", ".join(f"&zR{r}" for r in range(31))).encode()
    exe = repair.link(root/"mixed-probe",gmp,program,obj,
                      candidate|{"sail.c":instrument(candidate["sail.c"],probe)})
    return dict(cases=encode(rows),output=stdout,extra=encode(extra),extraOutput=seen,wrong=wrong,
                probe=repair.output(exe,str(WORDS)))


HEAD = r"^(?:static )?(?:\w+ )+\**%s\s*\([^{};]*\)\s*\{[^\n]*\n"


def body(source,name):
    """Text between the braces of one runtime function."""
    found = re.findall(HEAD%re.escape(name)+r"(.*?)^\}",source.decode(),re.M|re.S)
    check(len(found)==1,f"runtime function {name} {len(found)}")
    return found[0]


def instrument(source,probe):
    text = source.decode()
    for key,(name,_,inside,shared) in HELPERS.items():
        heads = re.findall("("+HEAD%re.escape(name)+")",text,re.M)
        check(len(heads)==1,"probe position "+name)
        text = text.replace(heads[0],heads[0]+f"  mixed_note(MIXED_{key}, {inside}, {shared});\n")
    first = "uint64_t bzhi_u64("
    return repair.swap(text,first,"#define MIXED_RUNTIME\n"+probe+first).encode()


def transcriptions(model,source):
    """The C quoted above each Lean definition is the C that is compiled."""
    quoted = {}
    for name,c in re.findall(r"^/- C ([^\n]+)\n(.*?)^-/$",model,re.M|re.S):
        check(body(source,name)==c,"transcribed text differs from the source of "+name)
        quoted[name] = digest(c.encode())
    helpers = {v[0] for v in HELPERS.values()}
    extra = {"safe_rshift","normalize_lbits","CREATE_OF(mach_int, sail_int)"}
    check(quoted.keys()==helpers|extra,"transcription inventory "+str(quoted.keys()^(helpers|extra)))
    return quoted


def observed(rows,result):
    """A Lean table of compiled results, replayed through the definitions."""
    names = list(HELPERS)
    def row(case,out):
        f,alias,word,lr,la,lb,*cells = case
        ints = ",".join(map(str,cells))
        return f"⟨{names.index(f)},{alias},{word},{lr},{la},{lb},[{ints}],[{','.join(map(str,out))}]⟩"
    blocks = []
    for n in range(0,len(rows),64):
        lines = ",\n  ".join(row(c,o) for c,o in zip(rows[n:n+64],result[n:n+64],strict=True))
        blocks.append(f"""def rows{n//64} : List Row := [
  {lines}]

theorem agrees{n//64} : rows{n//64}.all (fun x => decide (run x = some x.out)) = true := by
  decide +kernel

#print axioms agrees{n//64}
""")
    cases = {"sailIntGetUi":"scalar x (sailIntGetUi h 4)","machOfInt":"(machOfInt h 4).bind (scalar x)",
             "intOfMach":"heap x (intOfMach h r w)","fbitsOfLbits":"scalar x (fbitsOfLbits h a)",
             "sbitsOfLbits":"if (sbitsOfLbits h a).1 = a.len then scalar x (sbitsOfLbits h a).2 else none",
             "lbitsOfFbits":"out (lbitsOfFbits h r w b.len)","lbitsOfSbits":"out (lbitsOfSbits h r (b.len,w))",
             "copyLbits":"out (copyLbits h r a)","sailUnsigned":"heap x (sailUnsigned h r a)",
             "sailSigned":"heap x (sailSigned h r 0 a)","lengthLbits":"heap x (lengthLbits h r a)",
             "addBits":"out (addBits h r 0 a b)","subBits":"(subBits h r 0 a b).bind out",
             "addBitsInt":"out (addBitsInt h r 0 a 4)","subBitsInt":"out (subBitsInt h r 0 a 4)",
             "andBits":"(andBits h r a b).bind out","orBits":"(orBits h r a b).bind out",
             "xorBits":"(xorBits h r a b).bind out","notBits":"(notBits h r a).bind out",
             "eqBits":"(eqBits h a b).bind fun t => scalar x (if t then 1 else 0)",
             "zeros":"out (zeros h r 4)","zeroExtend":"(zeroExtend h r a 4).bind out",
             "signExtend":"(signExtend h r a 4).bind out","truncate":"(truncate h r 0 a 4).bind out",
             "append":"out (append h r a b)","append64":"out (append64 h ⟨len x,r⟩ a w)",
             "access":"scalar x (access h a 4)","updateLbits":"out (updateLbits h r a 4 w)",
             "subrange":"out (subrange h r 0 a 4 5)","slice":"(slice h r a 4 5).bind out",
             "setSlice":"(setSlice h r a 4 b).bind out","updateSubrange":"(updateSubrange h r a 4 5 b).bind out",
             "shiftl":"out (shiftl h r 0 a 4)","shiftr":"out (shiftr h r a 4)",
             "neqBits":"(neqBits h a b).bind fun t => scalar x (if t then 1 else 0)",
             "undefinedLbits":"out (undefinedLbits h r 4)","arithShiftr":"(arithShiftr h r a 4).bind out",
             "replicateBits":"(replicateBits h r a 4).bind out","getSliceInt":"(getSliceInt h r 4 3 5).bind out",
             "setSliceInt":"(setSliceInt h r 5 4 a).bind (heap x)"}
    check(list(cases)==names,"Lean dispatch")
    dispatch = "\n".join(f"  | {i} => {t}" for i,t in enumerate(cases.values()))
    return f"""import RuntimeMixedMore

/-! Generated from the output of the linked helper test on the candidate runtime. This compares
    the Lean definitions with compiled code on {len(rows)} operand rows. It does not extend past them. -/
namespace NiuePay.RuntimeMixedRows
open NiuePay.RuntimeMixed NiuePay.RuntimeMixedMore
set_option autoImplicit false

/-- cells and the end of out are the result, both operands and two integers. -/
structure Row where
  f : Nat
  alias : Nat
  word : U64
  lr : U64
  la : U64
  lb : U64
  cells : List Int
  out : List Int

def seen (h : Heap) : List Int := [h 1,h 2,h 3,h 4,h 5]
def len (x : Row) : U64 := if x.alias = 1 then x.la else if x.alias = 2 then x.lb else x.lr
def out (o : Out) : Option (List Int) := some ((o.len.toNat : Int) :: 0 :: seen o.heap)
def heap (x : Row) (h : Heap) : Option (List Int) := some (((len x).toNat : Int) :: 0 :: seen h)
def start (x : Row) : Heap := fun p => if p = 0 then 0 else x.cells.getD (p-1) 0
def scalar (x : Row) (v : U64) : Option (List Int) :=
  some (((len x).toNat : Int) :: (v.toNat : Int) :: seen (start x))

/-- Cell 0 is sail_lib_tmp1. The result shares cell 2 or 3 with an operand when alias is 1 or 2. -/
def run (x : Row) : Option (List Int) :=
  let h := start x
  let r := x.alias+1
  let a : LBits := ⟨x.la,2⟩
  let b : LBits := ⟨x.lb,3⟩
  let w := x.word
  match x.f with
{dispatch}
  | _ => none

"""+"\n".join(blocks)+"end NiuePay.RuntimeMixedRows\n"


def table():
    """Rows for Lean: the first cases of each helper with moderate widths, and the raw rows."""
    rows = []
    cases = valid()
    for n,f in enumerate(HELPERS):
        block = cases[n*CASES:(n+1)*CASES]
        rows += [c for c in block if max(c[4],c[5])<=130 and (f not in ("zeroExtend","signExtend","zeros","undefinedLbits","getSliceInt") or c[9]<=200)][:12]
    return rows+raw()


# (file, theorem that must fail, before, after, meaning)
EDITS = [
    ("RuntimeMixedModel","mask_value","if 64 ≤ n then 0","if 63 ≤ n then 0","definition"),
    ("RuntimeMixedModel","normalize_cell","put h tmp (h tmp - setUi 1)","put h tmp (h tmp - setUi 0)","definition"),
    ("RuntimeMixedModel","append_lbits","put h r (mul2exp (h a.bits) b.len)","put h r (mul2exp (h a.bits) a.len)","definition"),
    ("RuntimeMixedModel","append_64","⟨put h rop.bits (h rop.bits + setUi chunk),rop.len + 64⟩",
     "⟨put h rop.bits (h rop.bits + setUi chunk),rop.len + 63⟩","definition"),
    ("RuntimeMixedModel","vector_subrange_lbits","  let len := n - (m - 1)\n","  let len := n - m\n","definition"),
    ("RuntimeMixedModel","down_ends","if bound ≤ i then down","if bound < i then down","definition"),
    ("RuntimeMixedModel","update_lbits","⟨if bit = 0 then","⟨if bit = 1 then","definition"),
    ("RuntimeMixedModel","convert_sail_int_of_mach_int","def setSi (x : U64) : Int := x.toInt",
     "def setSi (x : U64) : Int := x.toNat","definition"),
    ("RuntimeMixedModel","shiftr_lbits","⟨put h r (tdiv2exp (h op.bits) (getUi (h n))),op.len⟩",
     "⟨put h r (mul2exp (h op.bits) (getUi (h n))),op.len⟩","definition"),
    ("RuntimeMixedProof","add_bits","(x + y)","(x - y)","result"),
    ("RuntimeMixedProof","sub_bits","(x - y)","(y - x)","result"),
    ("RuntimeMixedProof","not_bits","(~~~v)","v","result"),
    ("RuntimeMixedProof","sign_extend","(v.signExtend m)","(v.setWidth m)","result"),
    ("RuntimeMixedProof","slice_lbits","(v.extractLsb' start len)","(v.extractLsb' len start)","result"),
    ("RuntimeMixedProof","inserted_bit","j < start+n then","j < start+n+1 then","result"),
    ("RuntimeMixedProof","shiftl_lbits","(v <<< s)","(v >>> s)","result"),
    ("RuntimeMixedProof","convert_lbits_of_fbits","(small : len.toNat ≤ 64)","(small : len.toNat ≤ 65)","precondition"),
    ("RuntimeMixedProof","getUi_small","(fit : n < 2^64)","(fit : n ≤ 2^64)","precondition"),
    ("RuntimeMixedProof","append_lbits","(distinct : b.bits ≠ r)","(distinct : a.bits ≠ r)","precondition"),
    ("RuntimeMixedProof","slice_lbits","(distinct : op.bits ≠ r)","(distinct : s ≠ r)","precondition"),
    ("RuntimeMixedProof","moved","(distinct : src ≠ r)","(distinct : r = r)","precondition"),
    ("RuntimeMixedProof","normalize_cell","(rt : r ≠ tmp)","(rt : r = r)","precondition"),
    ("RuntimeMixedProof","bitvector_access","(lt : i < w)","(lt : i < 2^65)","precondition"),
    ("RuntimeMixedProof","convert_mach_int_of_sail_int","(hi : h op < 2^63)","(hi : h op ≤ 2^63)","precondition"),
    ("RuntimeMixedMore","neq_loop","then some true else neqLoop","then some false else neqLoop","definition"),
    ("RuntimeMixedMore","arith_shiftr","if op.len < s then op.len else s","if op.len < s then s else s","definition"),
    ("RuntimeMixedMore","replicate_steps","if i+1 < 2^31 then replicateLoop","if i+1 < 2^30 then replicateLoop","definition"),
    ("RuntimeMixedMore","arith_shiftr","(v.sshiftRight s)","(v >>> s)","result"),
    ("RuntimeMixedMore","get_slice_int","(h n >>> start)","(h n)","result"),
    ("RuntimeMixedMore","set_slice_int","y.getLsbD (j-start)","y.getLsbD j","result"),
    ("RuntimeMixedMore","arith_shiftr","(distinct : op.bits ≠ r)","(distinct : n ≠ r)","precondition"),
    ("RuntimeMixedMore","replicate_bits","(small : count < 2^31)","(small : count < 2^32)","precondition"),
]


def lean_controls(root,lean,files):
    """Each edit must first fail within the named theorem."""
    root.mkdir()
    env = dict(os.environ,LEAN_NUM_THREADS="1")
    base = root/"base"
    base.mkdir()
    def compile(folder,name,text,*path):
        (folder/(name+".lean")).write_text(text)
        return subprocess.run([lean/"lean","-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=folder,
                              env=env|{"LEAN_PATH":":".join(map(str,(folder,*path)))},stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,text=True)
    for name in MODULES:
        check(not compile(base,name,files[name]).returncode,"unedited module "+name)
    result = []
    for number,(file,theorem,before,after,kind) in enumerate(EDITS):
        folder = root/str(number)
        folder.mkdir()
        target = "RuntimeMixedMore" if file=="RuntimeMixedMore" else "RuntimeMixedProof"
        text,path = files[target],[base]
        if kind=="definition" and file!=target:
            edited = compile(folder,file,repair.swap(files[file],before,after))
            check(not edited.returncode,"edited definition does not compile "+edited.stdout[:300])
        elif kind=="definition":
            text = repair.swap(text,before,after)
        start = text.index("\ntheorem "+theorem+" ")+1
        stop = text.index("\n\n",start)
        if kind!="definition":
            block = repair.swap(text[start:stop],before,after)
            text,stop = text[:start]+block+text[stop:],start+len(block)
        cp = compile(folder,target,text,*path)
        lines = [int(n) for n in re.findall(rf"^{target}\.lean:(\d+):\d+: error",cp.stdout,re.M)]
        a,b = text.count("\n",0,start)+1,text.count("\n",0,stop)+1
        check(cp.returncode and lines and a<=min(lines)<=b,
              f"{kind} control {theorem} not rejected in place {sorted(lines)[:3]} {a}-{b}")
        print("control",kind,theorem,flush=True)
        result.append([file,kind,theorem,before,after])
    return result


def arguments(text,start):
    """Top-level arguments of the call whose bracket opens at start."""
    depth,items,last = 0,[],start+1
    for m in re.compile(r"[(),]").finditer(text,start):
        c = m[0]
        if c=="(":
            depth += 1
        elif c==")":
            depth -= 1
            if not depth:
                return [*items,text[last:m.start()].strip()]
        elif depth==1:
            items.append(text[last:m.start()].strip())
            last = m.end()
    raise ValueError("unclosed call")


FUNCTION = re.compile(r"^(?:static )?\w[\w ]*[ *](z\w+)\(([^;{]*)\)\n\{\n(.*?)^\}",re.M|re.S)
# The argument that the theorem does not allow to share the result cell.
EXCLUDED = {"append":2,"slice":1,"set_slice":5,"vector_update_subrange_lbits":4,
            "arith_shiftr":1,"replicate_bits":1,"set_slice_int":4}


def root(x):
    """The variable an argument names, without address, dereference, field or index."""
    return re.match(r"\w+",re.sub(r"[&*() ]","",x))[0]


def aliases(model):
    """Lexical scan of the generated calls whose theorem excludes a shared cell.

    A parameter is followed through every caller, so a cell with two names is seen. The scan
    trusts the shape of the generated C: each variable has its own cell and lbits values are
    copied only by the runtime. It is not a proof about C pointers."""
    text = model.decode("latin-1")
    functions = {}
    for m in FUNCTION.finditer(text):
        params = [re.split(r"[ *]",p.strip())[-1] for p in m[2].split(",") if p.strip() not in ("","void")]
        check(m[1] not in functions,"generated function repeated "+m[1])
        functions[m[1]] = params,m[3]
    pattern = re.compile(r"(?<!\w)("+"|".join(EXCLUDED)+r"|append_64)\(")
    sites,calls = [],{}
    for name,(params,code) in functions.items():
        for m in pattern.finditer(code):
            args = arguments(code,m.end()-1)
            row = calls.setdefault(m[1],dict(calls=0,inPlace=0,parameters=0,excluded=0))
            row["calls"] += 1
            place = {"set_slice":3,"set_slice_int":2}.get(m[1],1)
            same = re.sub(r"[&*() ]","",args[0])==re.sub(r"[&*() ]","",args[place])
            row["inPlace"] += same
            if m[1]=="append_64":
                row["excluded"] += not same
                continue
            pair = root(args[0]),root(args[EXCLUDED[m[1]]])
            row["parameters"] += any(x in params for x in pair)
            sites.append((m[1],name,pair))
    total = len(pattern.findall(text))
    check(total==sum(v["calls"] for v in calls.values()),"call outside a generated function")
    places = {}
    def callers(name):
        if name not in places:
            places[name] = [(f,arguments(code,m.end()-1)) for f,(_,code) in functions.items() if name+"(" in code
                            for m in re.finditer(r"(?<!\w)"+name+r"\(",code)]
        return places[name]
    followed = set()
    def origins(function,variable):
        """The variables that a name can stand for."""
        seen,todo,result = set(),[(function,variable)],set()
        while todo:
            f,x = item = todo.pop()
            if item in seen:
                continue
            seen.add(item)
            params = functions[f][0]
            if x not in params:
                result.add(x)
                continue
            for g,args in callers(f):
                check(len(args)==len(params),"arguments of "+f)
                followed.add((f,g))
                todo.append((g,root(args[params.index(x)])))
        return result
    for helper,f,(r,o) in sites:
        a,b = origins(f,r),origins(f,o)
        check(a and b,"unreached parameter in "+f)
        calls[helper]["excluded"] += bool(a & b)
    return dict(helpers=calls,functions=len(functions),callersFollowed=len(followed))


def probe_table(raw_output):
    lines = raw_output.decode().splitlines()
    m = re.fullmatch(r"words (\d+) returned (\d+) pending (\d+)",lines[0])
    check(m and int(m[1])==WORDS==int(m[2])+int(m[3]),"probe programs")
    rows = {k:list(map(int,v)) for k,*v in (l.split() for l in lines[1:])}
    check(list(rows)==list(HELPERS),"probe inventory")
    return dict(programs=lines[0],calls={HELPERS[k][0]:dict(zip(("calls","outside","shared"),v)) for k,v in rows.items()})


# Every GMP function in the quoted C, its trusted contract in RuntimeMixedModel, and the relevant
# sentence of the GMP manual. Operands are read before the destination changes.
CONTRACTS = {
    "mpz_set":("the value","assign op to rop"),
    "mpz_set_ui":("setUi","assign op to rop, op unsigned long"),
    "mpz_set_si":("setSi","assign op to rop, op signed long"),
    "mpz_get_ui":("getUi","least significant bits of the absolute value"),
    "mpz_get_si":("getSi","the value if it fits a signed long, otherwise unspecified"),
    "mpz_add":("Int addition","op1 + op2"),
    "mpz_add_ui":("Int addition","op1 + op2"),
    "mpz_sub":("Int subtraction","op1 - op2"),
    "mpz_sub_ui":("Int subtraction","op1 - op2"),
    "mpz_mul_2exp":("mul2exp","op1 times 2 raised to op2"),
    "mpz_fdiv_q_2exp":("fdiv2exp","quotient by 2 raised to b, rounded down"),
    "mpz_tdiv_q_2exp":("tdiv2exp","quotient by 2 raised to b, truncated"),
    "mpz_and":("land","bitwise and in two's complement"),
    "mpz_ior":("lor","bitwise inclusive or in two's complement"),
    "mpz_xor":("lxor","bitwise exclusive or in two's complement"),
    "mpz_setbit":("setbit","set one bit"),
    "mpz_clrbit":("clrbit","clear one bit"),
    "mpz_combit":("combit","complement one bit"),
    "mpz_tstbit":("tstbit","test one bit"),
}


def contracts(model):
    used = set()
    for c in re.findall(r"^/- C [^\n]+\n(.*?)^-/$",model,re.M|re.S):
        used |= set(re.findall(r"\bmpz_\w+",c))
    check(used==CONTRACTS.keys(),"GMP functions "+str(used^CONTRACTS.keys()))
    for name,(lean,_) in CONTRACTS.items():
        check(" " in lean or len(re.findall(rf"^def {lean} ",model,re.M))==1,"contract of "+name)
    return {k:list(v) for k,v in CONTRACTS.items()}


def calls(listing):
    """Calls in the pinned listing of the generated model."""
    result = {}
    for name,*_ in HELPERS.values():
        symbol = re.sub(r"CONVERT_OF\((\w+), (\w+)\)",r"convert_\1_of_\2",re.sub(r"COPY\((\w+)\)",r"copy_\1",
                        name.replace("UNDEFINED(lbits)","undefined_lbits")))
        result[name] = len(re.findall(rb"\bcall [^\n@]*@"+symbol.encode()+rb"\(",listing))
    return result


def alias_controls(model):
    """Edited calls that the alias scan must report."""
    found = []
    direct = re.search(rb"(?<!\w)slice\(&(zghz\d+), (zghz\d+),",model)
    text = model[:direct.start(2)]+direct[1]+model[direct.end(2):]
    found.append(["slice over its operand",aliases(text)["helpers"]["slice"]["excluded"]])
    head = model.index(b"\nvoid zElem_set(lbits *")
    inner = re.compile(rb"vector_update_subrange_lbits\(&(zghz\d+),").search(model,head)
    site = re.compile(rb"(?<!\w)zElem_set\([^;\n]*, (zghz\d+)\);").search(model,head)
    text = model[:site.start(1)]+inner[1]+model[site.end(1):]
    found.append(["shared cell through a parameter",
                  aliases(text)["helpers"]["vector_update_subrange_lbits"]["excluded"]])
    check([n for _,n in found]==[1,1],"alias controls "+str(found))
    return found


IMPORTS = "import RuntimeMixedMore\nopen NiuePay.RuntimeMixed NiuePay.RuntimeMixedMore"
FALSE = [
    "value (some (append (bank 1 1 0 0 0) 2 ⟨1,1⟩ ⟨1,2⟩)) 2 = some (2,3)",
    "value (some (append64 (bank 0 5 0 0 0) ⟨8,1⟩ ⟨16,2⟩ 7)) 1 = some (80,5*2^64+7)",
    "value (slice (bank 7 0 0 1 2) 1 ⟨3,1⟩ 4 5) 1 = some (2,3)",
    "value (setSlice (bank 0 1 0 1 0) 2 ⟨2,1⟩ 4 ⟨1,2⟩) 2 = some (2,2)",
    "value (updateSubrange (bank 0 1 0 1 1) 2 ⟨2,1⟩ 4 5 ⟨1,2⟩) 2 = some (2,2)",
    "value (some (addBits (bank 1 1 0 0 0) 0 0 ⟨2,1⟩ ⟨2,2⟩)) 0 = some (2,2)",
    "sailIntGetUi (bank (-1) 0 0 0 0) 1 = 0",
    "machOfIntCreate (bank (-1) 0 0 0 0) 1 = BitVec.ofInt 64 (-1)",
    "(machOfInt (bank (2^63) 0 0 0 0) 1).isSome = true",
    "value (some (shiftl (bank 1 0 0 (2^64) 0) 2 0 ⟨4,1⟩ 4)) 2 = some (4,0)",
    "value (some (updateLbits (bank 0 0 0 0 0) 2 ⟨4,1⟩ 4 2)) 2 = some (4,0)",
    "value (some (updateLbits (bank 0 0 0 4 0) 2 ⟨4,1⟩ 4 1)) 2 = some (4,0)",
    "value (some (lbitsOfFbits (bank 0 0 0 0 0) 1 1 65)) 1 = some (65,1)",
    "(subBits (bank 1 1 0 0 0) 3 0 ⟨2,1⟩ ⟨3,2⟩).isSome = true",
    "value (arithShiftr (bank 8 1 0 0 0) 1 ⟨4,1⟩ 2) 1 = some (4,12)",
    "value (replicateBits (bank 3 2 0 0 0) 1 ⟨2,1⟩ 2) 1 = some (4,15)",
]
