"""Read both constraint tests at every guarded choice and check a common policy."""
import argparse
from collections import Counter
import re
from pathlib import Path

import inner_observe
from execution_writes_paths import return_observation
import integrated_policy as policy
import operand_proofs as proof
from execution_dimensions import abi, check

REPORT = "ec8f9afe0b529858d1574614ab868170cf354173a502f4c5a478bc9d27e89a3a"
CALL = re.compile(r"\b(z\w+) = zConstrainUnpredictable\(z(Unpredictable_\w+)\);")
ASSERT = re.compile(r'\bsail_assert\(\w+, "(src/[\w.]+):(\d+)\.(\d+)-(\d+)\.(\d+)"\);')
IMPORTS = "import ConstraintRows\nopen NiuePay.IntegratedPolicy\nset_option maxRecDepth 16384"
FALSE = ["short 0 [2,4] = true","short 2 [1,4] = true","sites.length = 276",
         "switchOn aluKey rules = 0","emitted 2 16 0 2 = .undef 42347",
         "emitted 0 16 0 2 = .assertion","emitted 0 31 5 2 = .restore 5"]


def guard(raw,var):
    """Consume exactly the block through the assertion, including every temporary."""
    line = " ".join(raw.split())
    prefix = re.match(r"unit (z\w+); \1 = UNIT; \} ",line)
    if prefix:
        line = line[prefix.end():]
    names = re.findall(r"\bbool (z\w+);",line)
    choices = re.findall(r"\beq_zConstraint\(\w+, z(Constraint_\w+)\)",line)
    unit, = re.findall(r"\bunit (z\w+);",line)
    check(2<=len(choices)<=4 and len(names)==2*len(choices)-1 and
          len(set([var,unit]+names))==len(names)+2,"nonfresh guard temporaries")
    def test(i):
        return f"eq_zConstraint({var}, z{choices[i]})"
    def block(i,dst):
        if i==len(choices)-1:
            return f"{dst} = {test(i)};"
        cond,out = names[1+2*i:3+2*i]
        return (f"bool {cond}; {cond} = {test(i)}; bool {out}; if ({cond}) "
                f"{{ {out} = true; }} else {{ {block(i+1,out)} }} {dst} = {out};")
    out = names[0]
    location = ASSERT.search(line)
    check(location and line==f"{{ bool {out}; {{ {block(0,out)} }} unit {unit}; "
          f"{unit} = sail_assert({out}, "+location[0].split(", ",1)[1],"changed guard "+line[:160])
    return choices


def read_sites(packet,model,spans,source):
    checked,other = {},[]
    texts = {}
    sample = None
    for name,s in spans.items():
        if name==policy.CALL or b"zConstrainUnpredictable(" not in model[s]:
            continue
        body = model[s].decode()
        for m in CALL.finditer(body):
            var,key = m.groups()
            rest = body[m.end():m.end()+2100]
            span = ASSERT.search(rest)
            if not span:
                other.append((name,key))
                continue
            path,i,a,j,b = span.groups()
            if path not in texts:
                texts[path] = (packet/"inputs/new/arm-v9.4-a"/path).read_text().splitlines()
            site = path,int(i)
            check(i==j and int(a)+1==int(b)==len(texts[path][int(i)-1])-1 and site not in checked,
                  "bad guard span")
            raw = rest[:span.end()]
            actual = guard(raw,var)
            wanted,items = source[site]
            check(key==wanted and actual==items,"guard mismatch "+str(site))
            checked[site] = (name,key,items,actual)
            if key=="Unpredictable_ALUEXCEPTIONRETURN":
                sample = raw,var
    check(len(checked)==277 and len(other)==11 and
          Counter(k for _,k in other)==Counter(k for k,v in source.values() if not v) and
          model.count(b"zConstrainUnpredictable(")==290,"missed or extra choice")
    raw,var = sample
    rejected = []
    for name,edit in [("wrong operand",raw.replace("eq_zConstraint("+var+",","eq_zConstraint(zu,")),
                      ("condition",raw.replace("if (","if (!(")),
                      ("inverted",raw.replace("= true;","= false;")),
                      ("skip assertion",raw.replace("sail_assert(","sail_assert(true || "))]:
        check(raw!=edit,"empty mutation")
        try:
            guard(edit,var)
        except ValueError:
            rejected.append(name)
        else:
            raise ValueError("accepted "+name)
    return checked,other,rejected


def alu(text,body,c):
    sail = """function ALUExceptionReturn address = {
    if PSTATE.EL == EL2 then {
        throw(Error_Undefined())
    } else if PSTATE.M == M32_User | PSTATE.M == M32_System then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_ALUEXCEPTIONRETURN);
        assert(c == Constraint_UNDEF | c == Constraint_NOP);
        match c {
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    } else {
        AArch32_ExceptionReturn(address, SPSR_read(32))
    }
}"""
    check(text.count(sail)==1 and "function HaveAArch32EL(el) = (el == EL0)" in text,"ALU source")
    for name,n in [("User",16),("System",31)]:
        bits = f"0b{n:05b}"
        check(f"let M32_{name} : bits(5) = {bits}\n" in text and
              re.search(r"(z\w+) = UINT64_C\("+bits+r"\);\n  zM32_"+name+r" = \1;",c) and
              c.count(f"zM32_{name} = ")==1,"ALU mode")
    # The control projection in IntegratedPolicy.lean is for this exact body.
    # Check exception allocation, payload, span, cleanup and return edges separately.
    raw = body("zALUExceptionReturn").strip()
    pin = proof.digest(raw.encode())
    check(pin=="f66ec887e66747631508244f46a89e9a06b4592818c582c2510854764e260b71","ALU body")
    throws,calls = return_observation(raw)
    check(throws==[["Undefined","","src/v8_base.sail:42341.8-42341.32",0],
                   ["Undefined","","src/v8_base.sail:42347.14-42347.38",0]] and
          calls==["zgsz319970 = zEndOfInstruction(UNIT);",
                  "zcbz33532 = zAArch32_ExceptionReturn(zaddress, zgaz322990);"],"ALU exits")
    return pin


def extract(packet,arm):
    sites,text = policy.source(packet)
    rules = policy.select(sites)
    model,files,_ = policy.build.inputs(packet,arm)
    repaired,_ = policy.apply(model,rules)
    check(proof.digest(repaired)==policy.MODEL,"changed model")
    spans = abi.census.index(repaired)
    def body(k):
        return repaired[spans[k]].decode()
    candidate = body(policy.CALL)
    switch, = re.findall(r"  switch \(zwhich\) \{\n(.+?)\n  \}",candidate,re.S)
    rows = switch.splitlines()
    pairs = []
    for row in rows[:-1]:
        m = re.fullmatch(r"    case z(Unpredictable_\w+): zcbz35791 = z(Constraint_\w+); break;",row)
        check(m,"other switch arm")
        pairs.append(m.groups())
    check(pairs==list(rules.items()) and
          rows[-1]=="    default: zcbz35791 = z__UNKNOWN_Constraint(UNIT); break;","switch order")
    # Reuse the strict original return-path and default-choice reader after
    # consuming the inserted switch. No unrelated edit is allowed.
    old = candidate.replace("  switch (zwhich) {\n"+switch+"\n  }",policy.BEFORE)
    check(repaired.replace(candidate.encode(),old.encode(),1)==model,"unrelated policy edits")
    c = repaired.decode()
    keys,values = [abi.compare_enum(k,text,c) for k in ("Unpredictable","Constraint")]
    check((len(keys),len(values),values[2],values[4])==(79,29,"Constraint_UNDEF","Constraint_NOP"),
          "constraint enum")
    # Validate the old fallback independently of the new table.
    names = ["zUnpredictable_"+k for k in ("BASEOVERLAP","DATAOVERLAP","LDPOVERLAP",
             "MOPSOVERLAP31","VMSR","WBOVERLAPLD","WBOVERLAPST")]
    inner_observe.choices(text,c,lambda k:old if k==policy.CALL else body(k),names)
    check(b"#define EQUAL(type) eq_ ## type\n" in files["sail.h"] and
          "static bool EQUAL(zConstraint)(enum zConstraint op1, enum zConstraint op2) {\n"
          "  return op1 == op2;\n}" in c and
          b"unit sail_assert(bool b, const_sail_string msg)\n{\n  if (b) return UNIT;" in
          files["sail_failure.c"],"assertion primitives")
    pin = alu(text,body,c)
    checked,other,rejected = read_sites(packet,repaired,spans,sites)
    check(not any(k in rules for _,k in other),"unasserted policy change")
    table = [[*site,*r] for site,r in sorted(checked.items())]
    return dict(guards=table,unguarded=other,rules=pairs,keys=keys,values=values),dict(
        policy=policy.REPORT,alu=pin,assertions=len(table),unguarded=len(other),
        oldFailures=sum(policy.FALLBACK not in v for *_,v in table),rejected=rejected)


def generate(guards,rules,keys,values,unguarded):
    def indices(xs):
        return [values.index(x) for x in xs]
    cases = ", ".join(f"({keys.index(k)},{values.index(v)})" for k,v in rules)
    rows = ",\n  ".join(f"⟨{keys.index(k)},{indices(v)},{indices(c)}⟩" for *_,k,v,c in guards)
    key = keys.index("Unpredictable_ALUEXCEPTIONRETURN")
    return f"""import IntegratedPolicy
namespace NiuePay.IntegratedPolicy
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def rules : Rules := [{cases}]
def sites : List Site := [
  {rows}]
def others : List Key := {[keys.index(k) for _,k in unguarded]}
def aluKey : Key := {key}

theorem size : sites.length = 277 := by rfl
theorem original : (sites.filter (fun s => !checked [] s)).length = 194 := by decide
theorem unchanged : others.all (fun k => switchOn k rules == fallback) = true := by decide
theorem passes : sites.all (checked rules) = true := by decide
theorem valid (s : Site) (mem : s ∈ sites) :
    (∀ v, short v s.emitted = true ↔ v ∈ s.source) ∧
    switchOn s.key rules = pick rules s.key ∧
    pick rules s.key ∈ s.source ∧ short (switchOn s.key rules) s.emitted = true :=
  guarded rules sites passes s mem

theorem choice : switchOn aluKey rules = 2 := by decide
theorem transfer (el mode : Nat) (address : BitVec 32) :
    emitted el mode address (switchOn aluKey rules) =
      if el = 2 then .undef 42341
      else if mode = 16 ∨ mode = 31 then .undef 42347 else .restore address := by
  simp [alu_exact,choice,alu]

#print axioms size
#print axioms original
#print axioms unchanged
#print axioms passes
#print axioms valid
#print axioms choice
#print axioms transfer
end NiuePay.IntegratedPolicy
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name!="lean-bin")
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    data,report = extract(a.packet,a.arm)
    files = dict(IntegratedPolicy=(proof.HERE/"IntegratedPolicy.lean").read_text(),
                 ConstraintRows=generate(**data))
    print(report,flush=True)
    proof.seal(a,REPORT,files,data,report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
