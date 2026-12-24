"""Qualify the complete inner decoders of the three conversion handlers."""
import argparse
from pathlib import Path
import re

import concrete_vector as vector
import concrete_vector_bits as bits
import concrete_vector_convert as convert
import concrete_vector_select as select
import integrated_build as build
import operand_proofs as proof
from open_operands import abi,check,dims,read

REPORT = "2d17b7698fe522b5f2256e1105b0b68d5315b1ebf924a6069e6890f18a0fb533"

FIELDS = {"Rd":(0,5),"Rn":(5,5),"o1":(12,1),"sz":(22,1),"o2":(23,1),"U":(29,1),"Q":(30,1)}
ROUNDS = ["TIEEVEN","POSINF","NEGINF","ZERO"]
TAGS = ("bulk","away","fromInt")


def prototype(row):
    name = row["inner"]
    family = select.CONVERTERS.index(row["execute"])
    half,scalar = "_fp16_conv_" in name,name.endswith("_sisd")
    args = ["Rd","Rn"]
    if family==0:
        args.append("o1")
    if not half:
        args.append("sz")
    if family==0:
        args.append("o2")
    args.append("U")
    if not scalar:
        args.append("Q")
    check(list(map(tuple,row["fields"]))==[FIELDS[a] for a in args],"wrong field order "+name)
    return family,half,scalar,args


def original(row):
    family,half,scalar,args = prototype(row)
    name = row["inner"][1:].replace("zz","z")
    out = [f'function {name} ({", ".join(args)}) = {{']
    if half:
        out += ["    if not_bool(HaveFP16Ext()) then {","        throw(Error_Undefined())","    };"]
    out += ["    let 'd = UInt(Rd);","    let 'n = UInt(Rn);"]
    if not half and not scalar:
        out += ["    if (sz @ Q) == 0b10 then {","        throw(Error_Undefined())","    };"]
    out.append("    let 'esize = "+("16" if half else "(32 << UInt(sz))")+";")
    out.append("    let 'datasize = "+("esize" if scalar else "if Q == 0b1 then 128 else 64")+";")
    out.append("    let 'elements = "+("1" if scalar else "DIV(datasize, esize)")+";")
    if family!=2:
        mode = "FPDecodeRounding(o1 @ o2)" if family==0 else "FPRounding_TIEAWAY"
        out.append(f"    let rounding : FPRounding = {mode};")
    out.append("    let is_unsigned : bool = U == 0b1;")
    call = row["execute"][1:]+"(d, datasize, elements, esize, n, "
    out.append("    "+call+("" if family==2 else "rounding, ")+"is_unsigned)")
    return "\n".join(out)+"\n}"


def unsigned(a,source,size):
    return f"""
    int64_t @{a};
    {{
      RECREATE(lbits)(&@{a}Bits);
      CONVERT_OF(lbits, fbits)(&@{a}Bits, {source}, UINT64_C({size}), true);
      RECREATE(sail_int)(&@{a}Int);
      sail_unsigned(&@{a}Int, @{a}Bits);
      @{a} = CONVERT_OF(mach_int, sail_int)(@{a}Int);
    }}"""


def reject(half,line):
    pred = "@reject = not(true);" if half else """
    { uint64_t @pair;
      @pair = (zszz << 1) | zQ;
      @reject = (@pair == UINT64_C(0b10));
    }"""
    return """{
      bool @reject;
      #PRED
      unit @ok;
      if (@reject) {
        struct zexception @error;
        CREATE(zexception)(&@error);
        zError_Undefined(&@error, UNIT);
        COPY(zexception)(current_exception, @error);
        have_exception = true;
        COPY(sail_string)(throw_location, "src/instrs64.sail:#LINE.8-#LINE.32");
        KILL(zexception)(&@error);
        goto @exception;
        /* unreachable after throw */
        KILL(zexception)(&@error);
      } else { @ok = UNIT; }
    }""".replace("#PRED",pred).replace("#LINE",str(line))


WIDE = """
    int64_t @esize;
    { #SHIFT
      @esize = shl_mach_int(INT64_C(32), @shift);
    }"""
DATA = """
    int64_t @data;
    { bool @quad;
      @quad = (zQ == UINT64_C(0b1));
      if (@quad) { @data = INT64_C(128); } else { @data = INT64_C(64); }
    }"""
COUNT = """
    int64_t @elements;
    {
      RECREATE(sail_int)(&@sizeN);
      CONVERT_OF(sail_int, mach_int)(&@sizeN, zdatasizze);
      RECREATE(sail_int)(&@widthN);
      CONVERT_OF(sail_int, mach_int)(&@widthN, zesizze);
      RECREATE(sail_int)(&@lanesN);
      ediv_int(&@lanesN, @sizeN, @widthN);
      @elements = CONVERT_OF(mach_int, sail_int)(@lanesN);
    }"""
MODE = """
    { uint64_t @mode;
      @mode = (zo1 << 1) | zo2;
      zrounding = zFPDecodeRounding(@mode);
    }"""
CALL = """
    bool zis_unsigned;
    zis_unsigned = (zU == UINT64_C(0b1));
    {
      RECREATE(sail_int)(&@count);
      CONVERT_OF(sail_int, mach_int)(&@count, zelements);
      #RESULT = #TARGET(zd, zdatasizze, @count, zesizze, zn, #MODE zis_unsigned);
      if (have_exception) { goto @exception; }
    }"""


def generated(row,line):
    family,half,scalar,args = prototype(row)
    name = row["inner"]
    formals = ",".join("uint64_t z"+a.replace("z","zz") for a in args)
    out = [f"unit {name}({formals})"+"{ __label__ @case0,@finish0,@ret,@exception; unit @result;"]
    if half:
        out.append(reject(True,line))
    # Each successful single-pattern match introduces its binding in a
    # fresh scope. Unwind to the matching finish label on every return.
    locals_at = {0,2,4} if half else {1,3} if scalar else {1,2,4}
    current = "@result"
    ends = []
    names = ["zd","zn","zesizze","zdatasizze","zelements"]
    values = ["@d","@n","INT64_C(16)" if half else "@esize",
              "zesizze" if scalar else "@data","INT64_C(1)" if scalar else "@elements"]
    for k,(target,value) in enumerate(zip(names,values,strict=True)):
        if k<2:
            out.append(unsigned("dn"[k],("zRd","zRn")[k],5))
        if k==2 and not half:
            if not scalar:
                out.append(reject(False,line))
            out.append(WIDE.replace("#SHIFT",unsigned("shift","zszz",1)))
        if k==3 and not scalar:
            out.append(DATA)
        if k==4 and not scalar:
            out.append(COUNT)
        end = f'goto @finish{k}; }} @case{k}: ; sail_match_failure("{name[1:].replace("zz","z")}"); @finish{k}: ;'
        if k in locals_at:
            out.append(f"unit @saved{k};")
            end += f"{current} = @saved{k};"
            current = f"@saved{k}"
        ends.append(end)
        out.append("{")
        if k<4:
            out.append(f"__label__ @case{k+1}, @finish{k+1};")
        out.append(f"int64_t {target}; {target} = {value};")
    if family!=2:
        out.append("enum zFPRounding zrounding;")
        out.append(MODE if family==0 else "zrounding = zFPRounding_TIEAWAY;")
    call = CALL.replace("#RESULT",current).replace("#TARGET",row["execute"])
    out.append(call.replace("#MODE","" if family==2 else "zrounding,"))
    out.extend(reversed(ends))
    out.append("@ret: ; return @result; @exception: ; return UNIT; }")
    return "\n".join(out)


def match(expected,observed):
    env = {}
    for i,(x,y) in enumerate(zip(bits.TOKENS.findall(expected),bits.TOKENS.findall(observed),strict=True)):
        if x.startswith("@"):
            check((bits.LOCAL.fullmatch(y) or re.fullmatch(r"(?:case|finish_match)_\d+",y))
                  and env.setdefault(x[1:],y)==y,f"wrong decoder role {x} {y} at {i}")
        else:
            check(x==y,f"decoder token {i} expected {x} found {y}")
    check(len(set(env.values()))==len(env),"aliased decoder role")
    return env


def rounding():
    header = """enum zFPRounding zFPDecodeRounding(uint64_t zrmode) {
      __label__ @case0,@case1,@case2,@case3,@case4,@finish,@ret,@exception;
      enum zFPRounding @result;
    """
    body = [header]
    for i in range(5):
        body.append("{ __label__ @clean"+str(i)+",@after"+str(i)+";")
        if i<4:
            body.append(f"""
            uint64_t zb__{i};
            zb__{i} = zrmode;
            bool @test{i};
            @test{i} = (zb__{i} == UINT64_C(0b{i:02b}));
            if (!(@test{i})) {{ goto @case{i}; }}
            @result = zFPRounding_{ROUNDS[i]};""")
        else:
            body.append("enum zFPRounding @default; @default = zundefined_FPRounding(UNIT); @result = @default;")
        body.append(f"""
            goto @clean{i};
            /* unreachable after return */
            goto @finish;
            goto @after{i};
          @clean{i}: ;
            goto @ret;
          @after{i}: ;
          }}
        @case{i}: ;""")
    body.append("@finish: ; @ret: ; return @result; @exception: ; return zFPRounding_NEGINF; }")
    return "\n".join(body)


def bind(packet,model,bindings):
    root = packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    def file(k):
        return read(root/k,16<<20,pins[k]).decode()
    source = file("src/instrs64.sail")
    check("\nfunction HaveFP16Ext() = true\n" in file("src/impdefs.sail"),"wrong half feature setting")
    sail = "function FPDecodeRounding rmode = {\n    match rmode {\n"
    for i,mode in enumerate(ROUNDS):
        sail += f"      0b{i:02b} => {{\n          return(FPRounding_{mode})\n      }},\n"
    sail += "      _ => {\n          return(undefined : FPRounding)\n      }\n    }\n}"
    check(sail in file("src/v8_base.sail"),"rounding changed")
    spans = abi.census.index(model)
    fp = model[spans["zFPDecodeRounding"]]
    rounding_record = dict(sail=proof.digest(sail.encode()),generated=proof.digest(fp),roles=match(rounding(),fp.decode()))
    rows = []
    for row in bindings:
        if row["execute"] not in select.CONVERTERS:
            continue
        template = original(row)
        pos = source.index(template)
        delta = next((i for i,r in enumerate(template.splitlines(),1) if "throw(" in r),0)
        line = source.count("\n",0,pos)+delta
        body = model[spans[row["inner"]]]
        check(proof.digest(body)==row["decode"],"changed decoder")
        expected = generated(row,line)
        roles = match(expected,body.decode())
        reject_changes(expected,body.decode())
        family,half,scalar,args = prototype(row)
        rows.append(dict(inner=row["inner"],family=TAGS[family],half=half,scalar=scalar,
                         sail=proof.digest(template.encode()),generated=row["decode"],roles=roles,
                         fields=args,tag=row["tag"],positions=row["positions"]))
    check(len(rows)==48 and sum(r["positions"] for r in rows)==328,"unexpected sites")
    return rows,rounding_record


WORDS = """import ConcreteVectorDecode

namespace NiuePay.ConcreteVectorWords
open NiuePay.ConcreteVectorDecode
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Pattern where
  tag : Nat
  high : Nat
  shape : Shape
  size : Option Size
  rounding : Option Nat
  unsigned : Bool

def patterns : List Pattern := [
#PATTERNS]

def extract (high : Nat) : Fields :=
  let bit := fun (k : Nat) => high / 2^k % 2 == 1
  ⟨bit 12,bit 20,bit 19,bit 2,bit 13⟩

def agrees (p : Pattern) : Bool :=
  let f := extract p.high
  p.high < 2^22 && p.size == sailSize p.shape.half p.shape.scalar f.sz f.q &&
    (p.size.isNone || (p.rounding == sailMode p.shape.kind f.o1 f.o2 && p.unsigned == f.u))

theorem complete : patterns.length = 108 ∧ patterns.all agrees = true := by decide

def word (p : Pattern) (rd rn : RegNo) : Nat :=
  p.high * 1024 + rn.toNat * 32 + rd.toNat

theorem fields (p : Pattern) (h : p ∈ patterns) (rd rn : RegNo) :
    word p rd rn < 2^32 ∧ word p rd rn / 1024 = p.high ∧
    word p rd rn / 32 % 32 = rn.toNat ∧ word p rd rn % 32 = rd.toNat := by
  have valid := List.all_eq_true.mp complete.2 p h
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at valid
  have := (registers rd).2
  have := (registers rn).2
  unfold word
  omega

def reference (p : Pattern) (rd rn : RegNo) : Option Args :=
  p.size.map (fun size => ⟨size,rd.toNat,rn.toNat,p.rounding,p.unsigned⟩)

theorem allRegisters (p : Pattern) (h : p ∈ patterns) (rd rn : RegNo) :
    emitted p.shape (extract (word p rd rn / 1024)) rd rn = reference p rd rn := by
  have valid := List.all_eq_true.mp complete.2 p h
  simp only [agrees,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at valid
  rw [(fields p h rd rn).2.1,decode,sail,reference,← valid.1.2]
  rcases valid.2 with inv | ⟨m,u⟩
  · rw [Option.isNone_iff_eq_none.mp inv]
    rfl
  · rw [m,u]

#print axioms complete
#print axioms fields
#print axioms allRegisters
end NiuePay.ConcreteVectorWords
"""


def render(words,forms,rejected):
    lines = []
    for w in sorted([*forms,*rejected]):
        row = words[w]
        f = forms.get(w)
        family,half,scalar,_ = prototype(row)
        shape = f"⟨.{TAGS[family]},{str(half).lower()},{str(scalar).lower()}⟩"
        size = f"some ⟨{f.width},{f.count*f.width},{f.count}⟩" if f else "none"
        mode = f"some {f.mode}" if f and f.mode>=0 else "none"
        signedness = str(bool(f and f.unsigned)).lower()
        lines.append(f'  ⟨{row["tag"]},{w>>10},{shape},{size},{mode},{signedness}⟩')
    return WORDS.replace("#PATTERNS",",\n".join(lines))


FALSE = ["pair false true = 2","pair true false = 1","cMode .bulk true true = some 0",
         "cMode .away false false = some 0","cMode .fromInt false true = some 1",
         "(cSize false false true false).isSome = true","(cSize true true true true).isSome = false",
         "((31#5).setWidth 64).toNat = 32"]


def check_patterns(words,bindings,forms,rejected):
    # Prove the enumerated words exhaust all fields above the two register
    # indices by inclusion, distinctness and cardinality in each mask.
    inventory = {}
    for w in [*forms,*rejected]:
        r = words[w]
        check(w&1023==32 and w&r["mask"]==r["base"],"register representative")
        inventory.setdefault(r["tag"],set()).add(w>>10)
    for row in bindings:
        if row["execute"] in select.CONVERTERS:
            mask = row["mask"]
            check(mask&1023==0 and len(inventory[row["tag"]])==1<<(22-mask.bit_count()),
                  "selector gap "+row["inner"])
    check(len(set(w>>10 for w in [*forms,*rejected]))==108,"overlapping selector")


def runtime(text):
    # The two fixed inputs are one or five bits. Sizes and counts fit
    # the signed conversion routines and the divisor remains positive.
    definitions = {
        "mach_int CONVERT_OF(mach_int, sail_int)": "(const sail_int op){return mpz_get_si(op);}",
        "void CONVERT_OF(sail_int, mach_int)": "(sail_int *rop,const mach_int op){mpz_set_si(*rop,op);}",
        "mach_int shl_mach_int": "(const mach_int op1,const mach_int op2){return op1 << op2;}",
        "void sail_unsigned": "(sail_int *rop,const lbits op){mpz_set(*rop,*op.bits);}",
        "fbits safe_rshift": """(const fbits x,const fbits n){
            if (n >= 64) { return 0ul; } else { return x >> n; }
        }""",
        "void CONVERT_OF(lbits, fbits)": """(lbits *rop,const fbits op,const uint64_t len,const bool direction){
            rop->len = len;
            mpz_set_ui(*rop->bits, op & safe_rshift(UINT64_MAX, 64 - len));
        }""",
        "void ediv_int": """(sail_int *rop,const sail_int op1,const sail_int op2){
            if (mpz_sgn(op2) >= 0) { mpz_fdiv_q(*rop, op1, op2); }
            else { mpz_cdiv_q(*rop, op1, op2); }
        }"""}
    for head,tail in definitions.items():
        i = text.index(head+"(")
        source = text[i:text.index("\n}",i)+2]
        clean = re.sub(r"/\*.*?\*/|//[^\n]*"," ",source,flags=re.S)
        check(bits.TOKENS.findall(clean)==bits.TOKENS.findall(head+tail),"runtime "+head)


def reject_changes(expected,actual):
    for before,after in (("zis_unsigned = (zU ==","zis_unsigned = (zU !="),
                         ("zesizze, zn,","zesizze, zd,"),("if (have_exception)","if (!have_exception)")):
        changed = actual.replace(before,after,1)
        check(changed!=actual,"mutation missed "+before)
        try:
            match(expected,changed)
        except ValueError:
            continue
        raise ValueError("accepted decoder mutation "+after)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","vector","bits","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name!="lean-bin")
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = p.parse_args()
    _,evidence = dims.pinned(a.vector,vector.REPORT)
    _,proved = dims.pinned(a.bits,bits.REPORT)
    model,lib,_ = build.inputs(a.packet,a.arm)
    runtime(lib["sail.c"].decode())
    words,bindings = select.selected(a.packet,a.arm,model)
    check(evidence["bindings.json"]==proof.serialized(bindings),"different vector sites")
    forms,rejected = convert.forms(words)
    check(proved["ConcreteVectorForms.lean"]==bits.render(forms).encode(),"different selectors")
    check_patterns(words,bindings,forms,rejected)
    rows,mode = bind(a.packet,model,bindings)
    policy = vector.policy
    sites,_ = policy.source(a.packet)
    changed,_ = policy.apply(model,policy.select(sites))
    check(proof.digest(changed)==policy.MODEL and (rows,mode)==bind(a.packet,changed,bindings),
          "policy changed decoder")
    files = {key:(proof.HERE/(key+".lean")).read_text()
             for key in ("ConcreteVector","ConcreteVectorBits","ConcreteVectorDecode")}
    for name in ("ConcreteVector","ConcreteVectorBits"):
        check(files[name].encode()==proved[name+".lean"],"changed packed proof")
    files["ConcreteVectorWords"] = render(words,forms,rejected)
    report = dict(vector=vector.REPORT,bits=bits.REPORT,models=[build.REPORT,policy.REPORT],
                  valid=len(forms),rejected=len(rejected),sites=len(rows),positions=sum(r["positions"] for r in rows))
    imports = "import ConcreteVectorWords\nopen NiuePay.ConcreteVectorDecode"
    proof.seal(a,REPORT,files,dict(decoders=rows,rounding=mode),report,imports,FALSE)


if __name__=="__main__":
    main()
