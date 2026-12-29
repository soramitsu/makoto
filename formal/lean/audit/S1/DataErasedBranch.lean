import DataErasedBlock

/-! A checked pair of generators may analyze the two arms of an
    executable conditional. Keep the disjoint version ranges and
    the same join rule as the ordinary conditional. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev ArmWalk := Nat → List Nat → Sym → Option Out

def branch (f : Func) (c : Operand) (yes no : ArmWalk) : ArmWalk :=
  fun n vers σ => if σ.low n then do
    let t ← operand σ c
    guard (stays c)
    let a ← yes n vers (σ.assume (t.eq .yes))
    let b ← no (n+a.used) a.vers (σ.assume (t.eq .no))
    let arms := a.next.toList.map (Arm.mk (t.eq .yes) (σ.facts.length+1)) ++
      b.next.toList.map (Arm.mk (t.eq .no) (σ.facts.length+1))
    let (next,k,vers) ← Goal.joined f (n+a.used+b.used) b.vers σ arms
    return ⟨next,a.exits ++ b.exits,a.goals ++ b.goals,a.used+b.used+k,vers⟩
  else none

variable [Meaning] {p : Program} {f : Func} {entry : List (Option Term)}
    {Q : Store → Value → Prop} {L : Logic p f Q} {ini : Nat → Image}
    {cond : Operand} {site : Nat} {span : Span} {left right : ArmWalk}

/-- Like Goal.branches with arbitrary verified generators on the arms. -/
theorem fork {yes no : Block} (one : Runs L entry ini yes left) (two : Runs L entry ini no right) :
    Steps L entry ini ⟨.If cond yes no,site,span⟩ (branch f cond left right) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands
  simp only [branch] at ok
  split at ok <;> try contradiction
  rename_i old
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨t,known,_,copy,a,okA,b,okB,⟨next',j,vers1⟩,meet,rfl⟩ := ok
  have low := operandLow old known
  have goodA : Sound p L.tot a.goals := good.left
  have goodB : Sound p L.tot b.goals := good.right
  refine instruct found (by simp) (fun e bad real => real.1 (branchInvalid bad)) (fun d ran _ _ => ?_) (fun d v ran some => ?_)
  · obtain ⟨q,rfl,val⟩ := branched h.sim known copy ran
    refine ⟨_,rfl,fun n' le => ?_⟩
    have only : ∀ ρ1, Agree c ρ ρ1 → ∀ q', (t.eq (if q' then .yes else .no)).holds p ρ1 → q' = q := by
      intro ρ1 same q' yes
      have := Term.sameVal (p := p) low same
      cases q' <;> simp only [if_true,if_false,Bool.false_eq_true,Term.holdsEq,yesVal,noVal,← this,val,
        Image.node.injEq,Label.bool.injEq,and_true] at yes <;> exact yes.symm
    have arm : ∀ ρ1, Agree c ρ ρ1 → ∀ (mark : Nat) (τ : Sym), ∀ b' ∈ (a.next.toList.map (Arm.mk (t.eq .yes) mark) ++
        b.next.toList.map (Arm.mk (t.eq .no) mark)), b'.test.holds p ρ1 →
          (if q then a.next else b.next) = some τ → b' = Arm.mk (t.eq (if q then .yes else .no)) mark τ := by
      intro ρ1 same mark τ b' member yes at'
      rcases List.mem_append.mp member with member | member <;>
        simp only [List.mem_map,Option.mem_toList] at member <;> obtain ⟨σ',eq,rfl⟩ := member
      · have := only ρ1 same true yes
        subst this
        simp only [if_true] at at' ⊢
        rw [eq] at at'; cases at'; rfl
      · have := only ρ1 same false yes
        subst this
        simp only [if_false,Bool.false_eq_true] at at' ⊢
        rw [eq] at at'; cases at'; rfl
    have join : ∀ n'' ≤ n', ∀ τ, (if q then a.next else b.next) = some τ → ∀ s', Models p f ℓ c ρ τ s' →
        L.Go n'' (.block next::k) s' := by
      rintro n'' le' τ at' s' ⟨ρ1,same,h'⟩
      have low' : t.holds p ρ1 = t.holds p ρ1 := rfl
      obtain ⟨τ',ρ2,rfl,more,h2⟩ := arrive meet (arm := Arm.mk (t.eq (if q then .yes else .no)) _ τ)
        (by
          refine List.mem_append.mpr ?_
          cases q
          · right; simp only [if_false,Bool.false_eq_true] at at' ⊢; simp [at']
          · left; simp only [if_true] at at' ⊢; simp [at'])
        h' (factsMove old same h.facts)
        (by rw [Term.holdsEq,← Term.sameVal low same,val]; cases q <;> rfl)
        (fun b' member yes => arm ρ1 same _ τ b' member yes at')
      exact (lands n'' (by omega)).next τ' rfl s' ⟨ρ2,agree.trans ((same.trans (more.less (by omega))).less base.le),h2⟩
    have exits : ∀ n'' ≤ n', ∀ x ∈ (if q then a.exits else b.exits), ∃ k', unwind x.leave x.depth (.block next::k) = .ok k' ∧
        ∀ s', Models p f ℓ c ρ x.sym s' → L.Go n'' k' s' := by
      intro n'' le' x inside
      obtain ⟨k',out,all⟩ := (lands n'' (by omega)).exits x (by
        cases q
        · exact List.mem_append_right _ inside
        · exact List.mem_append_left _ inside)
      exact ⟨k',out,fun s' m => all s' (m.lift agree base.le)⟩
    cases q
    · exact two _ _ _ _ _ _ okB goodB ⟨by omega,(base.move agree (Nat.le_refl c)).past⟩ (machine.start no) (machine.init no) n' s _
        ⟨ρ,.refl,h.learn (noHolds.mpr val)⟩ fun n'' le' => ⟨join n'' le',exits n'' le'⟩
    · exact one _ _ _ _ _ _ okA goodA (base.move agree (Nat.le_refl c)) (machine.start yes) (machine.init yes) n' s _
        ⟨ρ,.refl,h.learn (yesHolds.mpr val)⟩ fun n'' le' => ⟨join n'' le',exits n'' le'⟩
  · obtain ⟨q,rfl,_⟩ := branched h.sim known copy ran
    contradiction

#print axioms fork
end Makoto.S1.Raw.Full.Goal.Erased
