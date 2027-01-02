import WindowsPausesCertificate

/-! Interpret the ordered evidence directly. Once generation has
    fixed the table, its obligations mention only the original Core
    and the emitted terms, with no execution or replay premise. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full.Goal
open Domain (Plan Tuple)
open Invocation (Request)

def Valid (p : Schema.Program) (e : Domain.Evidence) : Prop :=
  ∀ m, Follows p m → ∀ g ∈ e.grant ++ e.refusal, @Obligation.Valid m p g

def AllGoals (p : Schema.Program) (ts : List Transcript) : Prop :=
  ∀ t ∈ ts, ∀ e ∈ t, Valid p e.2

variable {k limit cap : Nat} {d : Plan} {q : Request} {args : Tuple} {bs : List UInt8}
    {t : Transcript} {ts : List Transcript}

theorem leafIff (ready : Domain.Ready bs q.depth d) {e : Leaf} {n : Nat}
    (used : sample k d q args e.1 = some (n,e.2)) :
    e.2.2 = true ↔ Valid d.core e.2.1 := by
  obtain ⟨a,made,_,ev,pass⟩ := sampled.mp used
  have ran := (readyRow (q := request q args e.1) ready).symm.trans made
  have base := (Invocation.ordinaryChecked (reconstructed ran).table).2.2.2.2.1
  have core := (caller ready ran).1
  rw [pass,validity ran,ev,← core]
  exact ⟨And.right,fun g => ⟨base,g⟩⟩

theorem singleGoals (ready : Domain.Ready bs q.depth d) :
    collect k d q cap true args = some t ↔
      collect k d q cap false args = some t ∧ ∀ e ∈ t, Valid d.core e.2 := by
  constructor
  · intro hit
    obtain ⟨es,walked,all,rfl⟩ := collected.mp hit
    refine ⟨collected.mpr ⟨es,walked,nofun,rfl⟩,?_⟩
    intro e mem
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,sampledAt,_⟩ := (visited walked).2 z m
    exact (leafIff (e := z) ready sampledAt).mp (all rfl _ m)
  rintro ⟨built,goals⟩
  obtain ⟨es,walked,_,rfl⟩ := collected.mp built
  refine collected.mpr ⟨es,walked,?_,rfl⟩
  intro _ z m
  obtain ⟨_,sampledAt,_⟩ := (visited walked).2 z m
  apply (leafIff (e := z) ready sampledAt).mpr
  exact goals (z.1,z.2.1) (List.mem_map.mpr ⟨z,m,rfl⟩)

theorem allRows (ready : Domain.Ready bs q.depth d) (inputs : List Tuple) :
    inputs.mapM (collect k d q cap true) = some ts ↔
    inputs.mapM (collect k d q cap false) = some ts ∧ AllGoals d.core ts := by
  induction inputs generalizing ts with
  | nil => cases ts <;> simp [AllGoals]
  | cons x xs ih =>
    have cons (t : Transcript) (ts : List Transcript) :
        AllGoals d.core (t::ts) ↔ (∀ e ∈ t, Valid d.core e.2) ∧ AllGoals d.core ts :=
      List.forall_mem_cons
    cases ts <;> simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,List.cons.injEq,singleGoals ready,ih,cons] <;>
      simp [and_assoc,and_comm,and_left_comm]

theorem replayIff : replay k bs q limit cap ts = some d ↔
    Domain.prepare bs q.depth limit = some d ∧ record k d q cap = some ts ∧ AllGoals d.core ts := by
  rw [replayed]
  exact and_congr_right fun ok => allRows (Domain.ready ok) d.inputs

theorem obligations (ok : Domain.prepare bs q.depth limit = some d)
    (made : record k d q cap = some ts) :
    AllGoals d.core ts ↔ Contract k bs q d := by
  have h := (replayIff (k := k) (cap := cap) (ts := ts) (q := q) (bs := bs)
    (limit := limit) (d := d)).symm.trans fromBytes
  simpa only [ok,made,true_and] using h

#print axioms leafIff
#print axioms singleGoals
#print axioms allRows
#print axioms replayIff
#print axioms obligations
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
