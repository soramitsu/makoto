"""Reconstitute the two exact bank terms and prove the ASR wrapper relation."""
from open_operands import check


def generate(banks,bindings):
    chunks = ["""import IntegratedWires

namespace NiuePay.IntegratedBank
open IntegratedWires EffectA32
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
"""]
    for name,bank in zip(("source","generated"),banks,strict=True):
        check(len(bank)==5 and all(len(row)==256 for row in bank),"shift rows")
        values = [(1<<198)+sum(d<<(6*i) for i,d in enumerate(xs)) if xs else 0
                  for row in bank for xs in row]
        term = ("def "+name+"Bank : List Nat := [\n  "+
                ",\n  ".join(",".join(map(str,values[i:i+8])) for i in range(0,len(values),8))+"]")
        check(bindings.count(term)==1,"wrong "+name+" bank")
        chunks.append(term+"\n")
    chunks.append("""
theorem wiring : generatedBank = sourceBank := by rfl

theorem checked : covers generatedBank = true := by decide +kernel

theorem arithmeticShift (x : BitVec 32) (n ci : Nat) (amount : n < 256) :
    rotate (fromC generatedBank) x.toNat 2 n ci = wrapper x n ci ∧
    rotate (fromSail sourceBank) x.toNat 2 n ci = wrapper x n ci := by
  have same := implemented generatedBank checked x n ci amount
  exact ⟨same,by rw [operations sourceBank generatedBank wiring] at same; exact same⟩

#print axioms wiring
#print axioms checked
#print axioms arithmeticShift
end NiuePay.IntegratedBank
""")
    return "".join(chunks)
