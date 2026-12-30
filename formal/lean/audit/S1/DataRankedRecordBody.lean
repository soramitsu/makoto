import DataRankedRecord

/-! The vector field either remains unchanged or comes from an
    earlier function whose body returns a bounded vector on every
    argument. Derive that fact from its equation, including calls
    on values outside the executable preconditions. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Records
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def helper (p : Program) (n i j : Nat) : Bool :=
  Prefix.fixed i j && p.specFns[j]?.any fun g => Vectors.result n Vectors.noneKnown g.body

def choose (p : Program) (n i : Nat) (large : Bool) (old : Nat) : Spec → Bool
  | ⟨.If _ ⟨.Call j _,ty,_⟩ ⟨.Field ⟨.Bound x,_,_⟩ k,_,_⟩,_,_⟩ =>
    x == old && k == index large && !isBool p ty && helper p n i j
  | _ => false

variable {p : Program} {M : Meaning} {n i j old : Nat}
    {v : View} {large : Bool} {e : Spec} {base words : Image}

theorem bounded (ok : helper p n i j = true) (sat : Extend.Holds p (Prefix.fixed i) M)
    (args : List Image) : @Meaning.value M j args ∈ Vectors.vectors (Vectors.alphabet p) n := by
  obtain ⟨prior,row⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨g,atFn,yes⟩ := (Option.any_eq_true ..).mp row
  rw [(sat j g args atFn prior).1]
  exact Vectors.bounded (Vectors.arbitrary p n _) yes

theorem selected (ok : choose p n i large old e = true) (sat : Extend.Holds p (Prefix.fixed i) M)
    (prev : v.bound old = record large base words)
    (inside : words ∈ Vectors.vectors (Vectors.alphabet p) n) :
    @mean M p v e ∈ Vectors.vectors (Vectors.alphabet p) n := by
  unfold choose at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨rfl,pos⟩,ty⟩,good⟩ := ok
  have fieldEq := vector large base words
  unfold field at fieldEq
  simp only [mean,ty,Bool.false_eq_true,if_false,either,prev,pos,fieldEq]
  split
  · exact bounded good sat _
  · exact inside

def accepts (p : Program) (n i : Nat) (large : Bool) (old : Nat) : Spec → Bool
  | ⟨.Let extra _ ⟨.Let block change ⟨.Let state pick out,_,_⟩,_,_⟩,_,_⟩ =>
    old != extra.id && old != block.id && block.id != state.id &&
      puts large old change && choose p n i large old pick && layout large state.id block.id out
  | _ => false

theorem closed (ok : accepts p n i large old e = true)
    (sat : Extend.Holds p (Prefix.fixed i) M) (cur : v.cur 0 = base)
    (inside : v.bound old ∈ pool p n large base) :
    @mean M p v e ∈ pool p n large base := by
  obtain ⟨words,hit,prev⟩ := List.mem_map.mp inside
  unfold accepts at ok
  split at ok <;> try contradiction
  rename_i extra x block change state pick out _ _ _ _ _ _
  simp only [Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,d⟩,write⟩,read⟩,finish⟩ := ok
  let u := v.bind extra.id (@mean M p v x)
  have atU : u.bound old = record large base words := by simp [u,View.bind,a,prev.symm]
  have empty := writes (M := M) (p := p) write atU
  let w := u.bind block.id (@mean M p u change)
  have atW : w.bound old = record large base words := by simp [w,View.bind,b,atU]
  have kept := selected read sat atW hit
  let z := w.bind state.id (@mean M p w pick)
  have stateEq : z.bound state.id = @mean M p w pick := by simp [z,View.bind]
  have blockEq : z.bound block.id = Countdown.blank := by simp [z,w,View.bind,d,empty]
  have head : z.cur 0 = base := cur
  simp only [mean]
  change @mean M p z out ∈ pool p n large base
  exact List.mem_map.mpr ⟨_,kept,(output finish head stateEq blockEq).symm⟩

#print axioms bounded
#print axioms selected
#print axioms closed
end Makoto.S1.Raw.Full.Goal.Ranked.Records
