import DataRankedVectorModel

/-! Two record layouts keep a vector and a scratch array beside
    fields copied from the original argument. Choosing an empty
    scratch array makes every write to it return the same array.
    The copies need no bounds and can be different for each input. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Records
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def field (x : Image) (i : Nat) := (x.children[i]?).getD .unit
def index (large : Bool) := if large then 1 else 0

def record (large : Bool) (base words : Image) : Image :=
  if large then .node .record [field base 0,words,Countdown.blank,field base 3,field base 4]
  else .node .record [words,Countdown.blank,field base 2]

def pool (p : Program) (n : Nat) (large : Bool) (base : Image) : List Image :=
  (Vectors.vectors (Vectors.alphabet p) n).map (record large base)

theorem available (p : Program) (n : Nat) (large : Bool) (base : Image) :
    record large base (Vectors.seed n) ∈ pool p n large base :=
  List.mem_map.mpr ⟨_,Vectors.available p n,rfl⟩

theorem vector (large : Bool) (base words : Image) :
    field (record large base words) (index large) = words := by cases large <;> rfl

theorem buffer (large : Bool) (base words : Image) :
    field (record large base words) (index large+1) = Countdown.blank := by cases large <;> rfl

def layout (large : Bool) (state block : Nat) : Spec → Bool
  | ⟨.Struct _ [⟨.Bound a,_,_⟩,⟨.Bound b,_,_⟩,⟨.Field ⟨.Local 0,_,_⟩ 2,_,_⟩],_,_⟩ =>
    !large && a == state && b == block
  | ⟨.Struct _ [⟨.Field ⟨.Local 0,_,_⟩ 0,_,_⟩,⟨.Bound a,_,_⟩,⟨.Bound b,_,_⟩,
      ⟨.Field ⟨.Local 0,_,_⟩ 3,_,_⟩,⟨.Field ⟨.Local 0,_,_⟩ 4,_,_⟩],_,_⟩ =>
    large && a == state && b == block
  | _ => false

variable {p : Program} {M : Meaning} {v : View} {large : Bool}
    {state block old : Nat} {e : Spec} {base words : Image}

theorem output (ok : layout large state block e = true) (cur : v.cur 0 = base)
    (s : v.bound state = words) (b : v.bound block = Countdown.blank) :
    @mean M p v e = record large base words := by
  unfold layout at ok
  split at ok <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    obtain ⟨⟨size,rfl⟩,rfl⟩ := ok
    simp only [mean,means,s,b,cur,size]
    rfl

def puts (large : Bool) (old : Nat) : Spec → Bool
  | ⟨.SeqUpdate ⟨.Field ⟨.Bound j,_,_⟩ k,_,_⟩ _ _,_,_⟩ =>
    j == old && k == index large+1
  | _ => false

theorem writes (ok : puts large old e = true) (prev : v.bound old = record large base words) :
    @mean M p v e = Countdown.blank := by
  unfold puts at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,pos⟩ := ok
  have empty := buffer large base words
  unfold field at empty
  simp only [mean,prev,pos,empty,Countdown.blankWrite]

#print axioms available
#print axioms vector
#print axioms buffer
#print axioms output
#print axioms writes
end Makoto.S1.Raw.Full.Goal.Ranked.Records
