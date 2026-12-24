"""Translate both field-indexed decision functions into Lean."""
from inner_enable_paths import FIELDS,ROOT,WIDTHS
from open_operands import check

HEAD = """import InnerEnable
namespace NiuePay.InnerEnable
open InnerEffects
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section
"""

TAIL = """
theorem projections : generated = source := by rfl

def decision (c : Bool) (x : Input) : Option Action :=
  (if c then generated else source) (low c) x

theorem decision_eq (x : Input) : decision true x = decision false x := by
  have h : low true = low false := by
    funext v n w
    exact low_eq v n w
  simp only [decision,projections,h,Bool.false_eq_true,↓reduceIte]

theorem domain (x : Input) :
    (decision false x).isSome = (x.sme || x.sve) := by
  cases m : x.sme <;> cases v : x.sve <;>
    simp only [decision,Bool.false_eq_true,↓reduceIte,source,m,v] <;> rfl

def before {ε : Type} (c : Bool) (x : Input) (entry : Transfer ε) (state : State) :=
  (decision c x).map (check c x entry state)

theorem enabled {ε : Type} (x : Input) (entry : Transfer ε) (state : State)
    (feat : (x.sme || x.sve) = true) :
    ∃ result, ∀ c, before c x entry state = some result := by
  obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp ((domain x).trans feat)
  refine ⟨check false x entry state a,fun c => ?_⟩
  cases c <;> simp [before,decision_eq,ok,shared]

def execute {ε : Type} (c : Bool) (x : Input) (entry : Transfer ε) (state : State)
    (s : Site) (word vl : Nat) (seed : Nat → Nat) :=
  let a := decode s word vl
  let table := if c then fromC else fromSail
  let op := if c then s.emitted else s.source
  (before c x entry state).bind
    (run c (!c) op a seed (table vl a.size)[a.pattern.toNat]?)

theorem execute_site {ε : Type} (x : Input) (entry : Transfer ε) (state : State)
    (feat : (x.sme || x.sve) = true) (s : Site) (mem : s ∈ sites)
    (word vl : Nat) (sel : Selected s vl) (left right : Nat → Nat) :
    ∃ after, execute false x entry state s word vl left = some after ∧
      execute true x entry state s word vl right = some after := by
  obtain ⟨mid,both⟩ := enabled x entry state feat
  obtain ⟨after,sail,c⟩ := every_site s mem word vl sel left right mid
  refine ⟨after,?_,?_⟩
  · unfold execute
    rw [both false]
    exact sail
  · unfold execute
    rw [both true]
    exact c

#print axioms projections
#print axioms decision_eq
#print axioms domain
#print axioms enabled
#print axioms execute_site
end
end NiuePay.InnerEnable
"""

FLAGS = dict(SM="sm",FEAT_SME="sme",FEAT_SVE="sve",FEAT_VHE="vhe",FEAT_SEL2="sel2",
             a322="a32EL2",a323="a32EL3",ns="ns")
REG = dict(CPTR_EL2="cptr2",CPTR_EL3="cptr3",CPACR_EL1="cpacr",
           HCR_EL2="hcr",SCR_EL3="scr",EDSCR="edscr")


def selector(k,roots):
    if k in FLAGS:
        return "x."+FLAGS[k]
    if k in roots:
        return "v"+str(roots[k])
    if k=="EL":
        return "x.el.toNat"
    bank,f = k.rsplit("_",1)
    start,width = FIELDS[bank][f]
    text = f"get x.{REG[bank]}.toNat {start} {width}"
    if width==1:
        text = "("+text+" == 1)"
    return text


def function(name,nodes,roots):
    lines = [f"def {name} (get : Nat → Nat → Nat → Nat) (x : Input) : Option Action :="]
    types = []
    for i,(key,children) in enumerate(nodes):
        if key=="value":
            if type(children) is bool:
                typ,expr = "Bool",str(children).lower()
            else:
                cause,el = children
                typ = "Action"
                if cause=="normal":
                    expr = ".normal"
                elif cause=="undefined":
                    expr = ".undef"
                elif cause=="unsupported":
                    typ,expr = "Option Action","none"
                else:
                    expr = f".access .{cause} {el}"
        else:
            kinds = {types[j] for j in children}
            if len(kinds)==1:
                typ, = kinds
            else:
                check(kinds=={"Action","Option Action"},"wrong types")
                typ = "Option Action"
            refs = [("some " if typ!=types[j] else "")+"v"+str(j) for j in children]
            val = selector(key,roots)
            check(len(children)==1<<WIDTHS.get(key,1),"decision width")
            if len(refs)==2:
                expr = f"if {val} then {refs[1]} else {refs[0]}"
            else:
                common = max(sorted(set(refs)),key=refs.count)
                expr = common
                for n,q in reversed(list(enumerate(refs))):
                    if q!=common:
                        expr = f"if {val} == {n} then {q} else "+expr
        lines.append(f"  let v{i} : {typ} := {expr}")
        types.append(typ)
    lines.append(f'  v{roots[ROOT]}')
    return "\n".join(lines)


def table(columns,roots):
    cols = [function(k,columns[j],{k:pair[j] for k,pair in roots.items()})
            for j,k in enumerate(("source","generated"))]
    return "\n\n".join([HEAD,*cols,TAIL])
