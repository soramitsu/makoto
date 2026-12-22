"""Bind the packed-register proof to both generated element helpers and lib/sail.c."""
import argparse
from dataclasses import asdict
from pathlib import Path
import re

import concrete_vector as vector
import concrete_vector_bind as loops
import concrete_vector_convert as convert
import concrete_vector_select as select
import integrated_build as build
import operand_proofs as proof
from open_operands import abi,check,dims,read

REPORT = "d926cbae0d5422b72b75d0e975f9d7ec18aaec71797b143f6f3334d493dcadf6"
TOKENS = re.compile(r'"[^"]*"|/\*.*?\*/|@\w+|\w+|\+\+|->|==|<=|>=|\S',re.S)
LOCAL = re.compile(r"(?:z(?:g[sha]|cb)z3|end_function_|cleanup_|end_cleanup_|end_block_exception_)\d+")

CHECK = """
{ bool @inBounds;
  { bool @natural;
    { RECREATE(sail_int)(&@zero);
      CONVERT_OF(sail_int, mach_int)(&@zero, INT64_C(0));
      @natural = gteq(ze, @zero);
    }
    bool @fits;
    if (@natural) {
      RECREATE(sail_int)(&@end);
      { RECREATE(sail_int)(&@next);
        { RECREATE(sail_int)(&@one);
          CONVERT_OF(sail_int, mach_int)(&@one, INT64_C(1));
          add_int(&@next, ze, @one);
        }
        mult_int(&@end, @next, zsizze);
      }
      RECREATE(sail_int)(&@length);
      length_lbits(&@length, #INPUT);
      @fits = lteq(@end, @length);
    } else { @fits = false; }
    @inBounds = @fits;
  }
  unit @checked;
  @checked = sail_assert(@inBounds, "src/builtins.sail:#LINE.40-#LINE.41");
}
"""

SLICE = """
{ RECREATE(sail_int)(&@hi);
  { RECREATE(sail_int)(&@limit);
    { #LIMIT }
    { RECREATE(sail_int)(&@delta);
      CONVERT_OF(sail_int, mach_int)(&@delta, INT64_C(1));
      sub_int(&@hi, @limit, @delta);
    }
  }
  RECREATE(sail_int)(&@lo);
  mult_int(&@lo, ze, zsizze);
  #ACTION
}
COPY(lbits)((*(&@ret)), @result);
goto @cleanup;
/* unreachable after return */
goto @after;
@cleanup: ;
goto @exit;
@after: ;
@exit: ;
goto @finish;
@exception: ;
goto @finish;
@finish: ;
}
"""

LIMIT_READ = """
RECREATE(sail_int)(&@offset);
mult_int(&@offset, ze, zsizze);
add_int(&@limit, @offset, zsizze);
"""

LIMIT_SET = """
RECREATE(sail_int)(&@following);
{ RECREATE(sail_int)(&@increment);
  CONVERT_OF(sail_int, mach_int)(&@increment, INT64_C(1));
  add_int(&@following, ze, @increment);
}
mult_int(&@limit, @following, zsizze);
"""

RUNTIME = {
    "normalize_lbits":"""
void normalize_lbits(lbits *rop) {
  /* TODO optimisation: keep a set of masks of various sizes handy */
  mpz_set_ui(sail_lib_tmp1, 1);
  mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, rop->len);
  mpz_sub_ui(sail_lib_tmp1, sail_lib_tmp1, 1);
  mpz_and(*rop->bits, *rop->bits, sail_lib_tmp1);
}""",
    "vector_subrange_lbits":"""
void vector_subrange_lbits(lbits *rop, const lbits op, const sail_int n_mpz, const sail_int m_mpz)
{
  uint64_t n = mpz_get_ui(n_mpz);
  uint64_t m = mpz_get_ui(m_mpz);
  rop->len = n - (m - 1ul);
  mpz_fdiv_q_2exp(*rop->bits, *op.bits, m);
  normalize_lbits(rop);
}""",
    "vector_update_subrange_lbits":"""
void vector_update_subrange_lbits(lbits *rop, const lbits op, const sail_int n_mpz,
                                  const sail_int m_mpz, const lbits slice)
{
  uint64_t n = mpz_get_ui(n_mpz);
  uint64_t m = mpz_get_ui(m_mpz);
  mpz_set(*rop->bits, *op.bits);
  rop->len = op.len;
  for (uint64_t i = 0; i < n - (m - 1ul); i++) {
    if (mpz_tstbit(*slice.bits, i)) {
      mpz_setbit(*rop->bits, i + m);
    } else {
      mpz_clrbit(*rop->bits, i + m);
    }
  }
}"""}

SAIL = {
    "Elem_read":"""function Elem_read (vector_name, e, size) = {
    assert(e >= 0 & (e + 1) * size <= 'N);
    return(vector_name[e * size + size - 1 .. e * size])
}""",
    "Elem_set":"""function Elem_set (vector_name__arg, e, size, value_name) = {
    vector_name : bits('N) = vector_name__arg;
    assert(e >= 0 & (e + 1) * size <= 'N);
    vector_name[(e + 1) * size - 1 .. e * size] = value_name;
    return(vector_name)
}"""}


def helper(name,body):
    writing = name=="Elem_set"
    source = "zvector_name"+("__arg" if writing else "")
    value = ", lbits zvalue_name" if writing else ""
    expected = f"void z{name}(lbits *@ret,lbits {source},sail_int ze,sail_int zsizze{value})"
    expected += "{ __label__ @cleanup,@after,@exit,@exception,@finish;"
    create = "RECREATE(lbits)(&@result);"
    if writing:
        expected += create+"COPY(lbits)(&@result,zvector_name__arg);"
    expected += CHECK.replace("#INPUT",source).replace("#LINE","205" if writing else "195")
    if writing:
        action = """vector_update_subrange_lbits(&@result, @result, @hi, @lo, zvalue_name);
                    unit @done; @done = UNIT;"""
    else:
        expected += create
        action = "vector_subrange_lbits(&@result, zvector_name, @hi, @lo);"
    expected += SLICE.replace("#LIMIT",LIMIT_SET if writing else LIMIT_READ).replace("#ACTION",action)
    roles = {}
    for token,actual in zip(TOKENS.findall(expected),TOKENS.findall(body),strict=True):
        if token.startswith("@"):
            check(LOCAL.fullmatch(actual) and roles.setdefault(token[1:],actual)==actual,"wrong role "+token)
        else:
            check(token==actual,"unexpected "+name+" token "+actual)
    check(len(set(roles.values()))==len(roles),"aliased scratch variable")
    return roles


def extract(packet,model,lib):
    base = packet/"inputs/new/arm-v9.4-a"
    pin = dict(abi.source.pin.arm(base,"new")[0]["inputs"])["src/builtins.sail"]
    sail = read(base/"src/builtins.sail",1<<20,pin).decode()
    runtime = lib["sail.c"].decode()
    spans = abi.census.index(model)
    entries = {}
    for name,expected in SAIL.items():
        check(sail.count(expected)==1,"unexpected built-in "+name)
        body = model[spans["z"+name]].decode()
        entries[name] = dict(sail=proof.digest(expected.encode()),generated=proof.digest(body.encode()),
                             roles=helper(name,body))
    for name,expected in RUNTIME.items():
        i = runtime.index("void "+name+"(")
        body = runtime[i:runtime.index("\n}",i)+2]
        check(TOKENS.findall(expected)==TOKENS.findall(body),"runtime operation "+name)
        entries[name] = dict(runtime=proof.digest(body.encode()))
    return entries


FORMS = """import ConcreteVectorBits

namespace NiuePay.ConcreteVectorForms
open NiuePay.ConcreteVector NiuePay.ConcreteVectorBits
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Form where
  word : Nat
  tag : Nat
  width : Nat
  count : Nat
  toFloat : Bool
  unsigned : Bool
  mode : Int
  deriving DecidableEq

def forms : List Form := [
#FORMS]

def legal (f : Form) : Bool :=
  let bit := fun (n : Nat) => f.word / 2^n % 2
  let size := if bit 19 = 1 then 16 else if bit 22 = 1 then 64 else 32
  let scalar := bit 28 == 1
  let data := if scalar then size else if bit 30 = 1 then 128 else 64
  let op := f.word / 2^12 % 16
  let mode : Int := if op = 13 then -1 else if op = 12 then 4 else ↑(2 * bit 12 + bit 23)
  f.width == size && f.count * f.width == data &&
    (scalar || f.count > 1) && f.unsigned == (bit 29 == 1) &&
    f.toFloat == (op == 13) && f.mode == mode &&
    (op == 10 || op == 11 || op == 12 || op == 13)

theorem inventory : forms.length = 96 ∧ forms.all legal = true := by decide

theorem parameters (f : Form) (h : f ∈ forms) :
    0 < f.width ∧ f.count * f.width ≤ 128 := by
  have shaped : forms.all (fun x => decide (0 < x.width ∧ x.count*x.width ≤ 128)) = true := by decide
  rw [List.all_eq_true] at shaped
  exact of_decide_eq_true (shaped f h)

theorem admitted {σ : Type} (f : Form) (h : f ∈ forms) (op : Convert f.width σ)
    (src prior : BitVec 128) (s : σ) (merge : Bool) :
    (packed op (src.setWidth (f.count*f.width)) ((f.count:Int)-1) (f.count+1) 0
      (initial f.count merge prior) s).map (view f.width) =
    some (foreachLane op (lane f.width src) (List.range' 0 f.count)
      (start f.count merge (lane f.width prior)) s) :=
  packedAgreement op src prior s f.count merge (parameters f h).1 (parameters f h).2

#print axioms inventory
#print axioms parameters
#print axioms admitted
end NiuePay.ConcreteVectorForms
"""


def render(forms):
    rows = [f"  ⟨{f.word},{f.tag},{f.width},{f.count},{str(f.to_float).lower()},"
            f"{str(f.unsigned).lower()},{f.mode}⟩" for f in forms.values()]
    return FORMS.replace("#FORMS",",\n".join(rows))


FALSE = ["length64 15 0 = 15","length64 127 112 = 17",
         "input 16 (65536#128) 1 = 0","lane 16 (65536#128) 0 = 1",
         "writeBit 0 16 true = 1","writeBit 1 0 false = 1",
         "write 0 1 (1#16) = 1","initial 2 true 1 = 1"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","vector","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name!="lean-bin")
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = p.parse_args()
    _,evidence = dims.pinned(a.vector,vector.REPORT)
    model,lib,_ = build.inputs(a.packet,a.arm)
    words,bindings = select.selected(a.packet,a.arm,model)
    check(evidence["bindings.json"]==proof.serialized(bindings),"different vector sites")
    forms,_ = convert.forms(words)
    check(evidence["forms.json"]==proof.serialized([asdict(f) for f in forms.values()]),"different forms")
    entries = extract(a.packet,model,lib)
    roles = loops.bind(a.packet,model,bindings)
    check(evidence["arithmetic.json"]==proof.serialized(roles),"different loops")
    policy = vector.policy
    sites,_ = policy.source(a.packet)
    changed,_ = policy.apply(model,policy.select(sites))
    check(proof.digest(changed)==policy.MODEL,"different policy")
    check(entries==extract(a.packet,changed,lib) and roles==loops.bind(a.packet,changed,bindings),
          "inconsistent policy helpers")
    files = {key:(proof.HERE/(key+".lean")).read_text() for key in ("ConcreteVector","ConcreteVectorBits")}
    check(files["ConcreteVector"].encode()==evidence["ConcreteVector.lean"],"changed loop proof")
    files["ConcreteVectorForms"] = render(forms)
    report = dict(vector=vector.REPORT,models=[build.REPORT,policy.REPORT],forms=len(forms))
    imports = "import ConcreteVectorForms\nopen NiuePay.ConcreteVectorBits"
    proof.seal(a,REPORT,files,dict(entries=entries),report,imports,FALSE)


if __name__=="__main__":
    main()
