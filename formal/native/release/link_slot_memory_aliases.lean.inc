import SlotArguments
namespace Norito.Release.SlotStackAliases
open Norito.Native.Flow Norito.Release.SlotArguments Norito.Release.LinkSlotMemory

abbrev FactSet := List (Nat × List Int)

def supportsAffine (facts : FactSet) (w depth : Nat) (dst : Nat × List Int) : Bool :=
  match SlotArguments.source w dst.1 with
  | none => false
  | some (r,k) =>
    if r == 31 then dst.2.contains (-(depth : Int)+k)
    else facts.any fun src => src.1 == r && src.2.all (fun off => dst.2.contains (off+k))

def holds (top : Int) (regs : Regs) (facts : FactSet) :=
  ∀ a ∈ facts, ∃ off ∈ a.2, regs a.1 = BitVec.ofInt 64 (top+off)

theorem transferAffine {top old new facts w depth dst} (ok : supportsAffine facts w depth dst = true)
    (prior : holds top old facts) (step : permits top old new w depth) :
    ∃ off ∈ dst.2, new dst.1 = BitVec.ofInt 64 (top+off) := by
  unfold supportsAffine at ok
  cases hs : SlotArguments.source w dst.1 with
  | none => simp [hs] at ok
  | some pair =>
    obtain ⟨r,k⟩ := pair
    have reg := step _ _ _ hs
    by_cases stack : r = 31
    · subst r
      refine ⟨-(depth : Int)+k,by simpa [hs,List.contains_iff_mem] using ok,?_⟩
      rw [reg,if_pos (by decide),← BitVec.ofInt_add]
      congr 1; omega
    · have ns : (r == 31) = false := by simp [stack]
      simp only [hs, ns, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok
      obtain ⟨item,member,src,allowed⟩ := ok
      obtain ⟨off,mem,val⟩ := prior _ member
      refine ⟨off+k,allowed _ mem,?_⟩
      have neq : (r == 31) = false := by simp [stack]
      rw [reg,neq,if_neg (by decide),←src,val,← BitVec.ofInt_add]
      congr 1; omega

/-- Full-width A64 CSEL only. Neither zero-register input is a stack alias. -/
def selectSources (w r : Nat) : Option (Nat × Nat) := do
  guard (w &&& 0xffe00c00 == 0x9a800000 && bits w 0 5 == r)
  let a := bits w 5 5
  let b := bits w 16 5
  guard (a != 31 && b != 31)
  return (a,b)

def choiceEffect (w : Nat) (old new : Regs) :=
  ∀ r a b, selectSources w r = some (a,b) → new r = old a ∨ new r = old b

def supplies (facts : FactSet) (r : Nat) (offsets : List Int) :=
  facts.any fun src => src.1 == r && src.2.all offsets.contains

theorem supplied {top old facts r offsets} (prior : holds top old facts)
    (ok : supplies facts r offsets = true) :
    ∃ off ∈ offsets, old r = BitVec.ofInt 64 (top+off) := by
  simp only [supplies,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨src,member,eq,valid⟩ := ok
  obtain ⟨off,mem,val⟩ := prior src member
  exact ⟨off,valid _ mem,eq ▸ val⟩

def supports (facts : FactSet) (w depth : Nat) (dst : Nat × List Int) : Bool :=
  match selectSources w dst.1 with
  | some (a,b) => supplies facts a dst.2 && supplies facts b dst.2
  | none => supportsAffine facts w depth dst

theorem transfer {top old new facts w depth dst} (ok : supports facts w depth dst = true)
    (prior : holds top old facts) (step : permits top old new w depth) (choice : choiceEffect w old new) :
    ∃ off ∈ dst.2, new dst.1 = BitVec.ofInt 64 (top+off) := by
  unfold supports at ok
  cases h : selectSources w dst.1 with
  | none => exact transferAffine (by simpa [h] using ok) prior step
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only [h,Bool.and_eq_true] at ok
    rcases choice _ _ _ h with l|r
    · rw [l]; exact supplied prior ok.1
    · rw [r]; exact supplied prior ok.2

inductive AliasRun (e : Env) (f : Body) (roots : Roots) : Point → Regs → Prop where
  | entry (regs) : AliasRun e f roots ⟨f.start,0⟩ regs
  | step (prior : AliasRun e f roots ⟨p,d⟩ regs) (word : (p,w) ∈ f.code)
      (decode : eval e f.start f.finish w ⟨p,d⟩ = some edges) (edge : .localStep q ∈ edges)
      (reg : permits (roots 31) regs after w d) (select : choiceEffect w regs after) :
      AliasRun e f roots q after

def rowOK (env : Env) (f : Body) (facts : Nat → FactSet) (pair : Nat × Nat) : Bool :=
  let d := f.depth pair.1
  match eval env f.start f.finish pair.2 ⟨pair.1,d⟩ with
  | none => false
  | some edges => edges.all fun edge => match edge with
    | .localStep q => f.depth q.pc == q.depth &&
        (facts q.pc).all (supports (facts pair.1) pair.2 d)
    | _ => true

theorem invariant {env f facts q regs roots} (first : facts f.start = [] ∧ f.depth f.start = 0)
    (all : f.code.all (rowOK env f facts) = true) (run : AliasRun env f roots q regs) :
    f.depth q.pc = q.depth ∧ holds (roots 31) regs (facts q.pc) := by
  induction run with
  | entry rs => exact ⟨first.2,by simp [holds,first.1]⟩
  | @step p d regs w edges q after prior word decode edge reg choice ih =>
    have checked := List.all_eq_true.mp all _ word
    unfold rowOK at checked
    simp only [ih.1,decode,List.all_eq_true] at checked
    have nextFacts := Bool.and_eq_true_iff.mp (checked _ edge)
    exact ⟨eq_of_beq nextFacts.1, fun fact m => transfer (List.all_eq_true.mp nextFacts.2 _ m) ih.2 reg choice⟩

structure Store where
  pc : Nat
  word : Nat
  base : Nat
  offset : Int
  width : Nat
  origins : List Int

def siteOK (f : Body) (facts : Nat → FactSet) (owns : Bool) (s : Store) :=
  f.code.contains (s.pc,s.word) && (facts s.pc).contains (s.base,s.origins) &&
  decodeWrite s.word == some (.immediate s.base s.offset s.width) &&
  s.origins.all (fun off => decide (off+s.offset+s.width ≤ limit owns))

theorem bounded {env f facts owns roots d regs s}
    (first : facts f.start = [] ∧ f.depth f.start = 0) (all : f.code.all (rowOK env f facts) = true)
    (valid : siteOK f facts owns s = true) (run : AliasRun env f roots ⟨s.pc,d⟩ regs) :
    ∃ off ∈ s.origins, regs s.base = BitVec.ofInt 64 (roots 31+off) ∧
      off+s.offset+s.width ≤ limit owns := by
  simp only [siteOK,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,decide_eq_true_eq] at valid
  obtain ⟨off,mem,val⟩ := (invariant first all run).2 _ valid.1.1.2
  exact ⟨off,mem,val,valid.2 off mem⟩

theorem intact {env f facts owns roots d regs s top} {a b : Int → α}
    (first : facts f.start = [] ∧ f.depth f.start = 0) (all : f.code.all (rowOK env f facts) = true)
    (valid : siteOK f facts owns s = true) (run : AliasRun env f roots ⟨s.pc,d⟩ regs)
    (mapped : ∀ off ∈ s.origins, 0 ≤ roots 31+off+s.offset ∧ roots 31+off+s.offset < 2^64)
    (effect : let addr : Int := (regs s.base + BitVec.ofInt 64 s.offset).toNat
              writesWithin a b addr (addr+s.width))
    (frame : roots 31 + limit owns ≤ top-8) : savedBytes a b top := by
  obtain ⟨off,mem,reg,bound⟩ := bounded first all valid run
  have map := mapped _ mem
  have addr : ((regs s.base + BitVec.ofInt 64 s.offset).toNat : Int) = roots 31+off+s.offset := by
    rw [reg,← BitVec.ofInt_add,BitVec.toNat_ofInt,Int.emod_eq_of_lt map.1 (by simpa using map.2)]
    exact Int.toNat_of_nonneg map.1
  dsimp only at effect
  rw [addr] at effect
  apply belowSlot effect
  omega

end Norito.Release.SlotStackAliases
