import DataErasedVarintFoldStep

/-! The error path leaves the mutable offset untouched and implies overflow.
    The successful path returns the exact fold and the next offset. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
attribute [local instance] wire

def tag (r : Term) (i : Nat) := (Term.tag 3 r).eq (.int i)
def result (i : Nat) (x : Term) := Term.node (.Enum 3) (.variant i) (.cons x .nil)
def error (r x : Term) := r.eq (result 1 x)
def unwrap (x other : Term) := Term.ite (tag x 0) (payload x) other

variable {p : Program} {ρ : Valuation} {r x t : Term} {v : Nat → Term}

theorem failed (k : (error r x).holds p ρ) : ¬ (tag r 0).holds p ρ := by
  simp [error,result] at k
  simp [tag,k,Image.tag,Image.int]

def vacuous (r x t : Term) : Rule :=
  ⟨⟨[error r x],(tag r 0).imp t,[]⟩,by
    intro p ρ _ facts
    rw [Term.imp,Term.holdsImp]
    exact fun h => (failed (facts _ (.head _)) h).elim⟩

def unchanged (r s : Term) : Rule :=
  ⟨⟨[],(tag r 1).imp (s.eq s),[]⟩,by
    intro p ρ _ _;simp [Term.imp]⟩

def capacity (v : Nat → Term) := (sum v 1).le maximum

def errors (v : Nat → Term) (other : Term) : List Rule :=
  let r := v 18
  [vacuous r (v 17) (capacity v),vacuous r (v 17) ((unwrap r other).eq (sum v 1)),
   vacuous r (v 17) ((v 1).eq (endAt v)),unchanged r (v 1),
   ⟨⟨[order v,overflow v,pos v],(capacity v).imp (tag r 0),[]⟩,by
     intro p ρ _ facts
     simp [order,overflow,pos,radix,Little.mul,numeric,sum,valRead] at facts
     simp [capacity,maximum,sum,valRead,Term.imp,facts.2.2]
     omega⟩]

def returned (v : Nat → Term) := (v 11).eq (result 0 (v 6))
def exit (v : Nat → Term) :=
  [interval v 7,pos v,bump v,Scan.no (v 8),(v 6).eq (sum v 7),Little.word (v 6)]

theorem exactValue (facts : ∀ t ∈ exit v, t.holds p ρ) :
    (v 6).val p ρ = (sum v 1).val p ρ ∧ (capacity v).holds p ρ := by
  simp [exit,interval,pos,bump,Scan.test,Scan.no,Term.no,Little.word,Little.unsigned] at facts
  obtain ⟨start,at',test,off,data,range⟩ := facts
  have done := Scan.reject.mp (test.symm.trans off)
  have eq : (v 6).val p ρ = (sum v 1).val p ρ := by
    rw [data,sum,sum,valRead,valRead,at',show ((v 7).val p ρ).num = ((v 3).val p ρ).num by omega]
  exact ⟨eq,by rw [capacity,Term.holdsLe,← eq];exact range.2⟩

def after (v : Nat → Term) (other : Term) : List Rule :=
  let r := v 11
  [⟨⟨exit v,(tag r 0).imp (capacity v),[]⟩,by
    intro p ρ _ facts;rw [Term.imp,Term.holdsImp];exact fun _ => (exactValue facts).2⟩,
   ⟨⟨[returned v],(capacity v).imp (tag r 0),[]⟩,by
     intro p ρ _ facts
     simp [returned,result] at facts
     simp [Term.imp,tag,r,facts,Image.tag]⟩,
   ⟨⟨returned v :: exit v,(tag r 0).imp ((unwrap r other).eq (sum v 1)),[]⟩,by
     intro p ρ _ facts
     obtain ⟨ret,f⟩ := List.forall_mem_cons.mp facts
     have h := (exactValue f).1
     simp [returned,result] at ret
     rw [Term.imp,Term.holdsImp]
     intro yes
     rw [Term.holdsEq,unwrap,Term.valIte,if_pos yes]
     simp [payload,r,ret,chosen,h]⟩,
   ⟨⟨[(v 10).eq (v 9),(v 9).eq (endAt v)],(tag r 0).imp ((v 10).eq (endAt v)),[]⟩,by
     intro p ρ _ facts
     rw [Term.imp,Term.holdsImp]
     simp only [List.forall_mem_cons,Term.holdsEq] at facts
     obtain ⟨a,b,_⟩ := facts
     exact fun _ => a.trans b⟩,
   ⟨⟨[returned v],(tag r 1).imp ((v 10).eq (v 1)),[]⟩,by
     intro p ρ _ facts
     simp [returned,result] at facts
     simp [Term.imp,tag,r,facts,Image.tag,Image.int]⟩]

def emptyRead := (Term.int 0).inside (.node (.Seq (.Int .U64)) .list .nil)

def rules (g : Obligation) :=
  let v := localSlot g
  let other := (fallback g.claim).getD .nil
  [impossible (v 3) emptyRead] ++ init v ++ bounds v ++ [monotone g] ++
    stepRules v ++ errors v other ++ after v other

#print axioms failed
#print axioms exactValue
#print axioms after
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
