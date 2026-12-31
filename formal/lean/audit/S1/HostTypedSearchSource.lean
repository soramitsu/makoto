import HostTypedSearchProofs

/-! Search produces data only. It does not call the acceptance rule.
    The independent replay operation has no dependency on search,
    samples, pivot bounds or symbolic demand collection. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ranked.LexRank Ranked.LexRank.Symbolic
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

structure Proposal where
  scheme : Ranked.LexRank.Groups.Scheme
  hints : Symbolic.Table
  witnesses : Guarded.Witnesses
  certificate : Combinations.Certificate

def assemble (p : Schema.Program) (t : Packet) (d limit : Nat) (h : Symbolic.Table) : Proposal :=
  ⟨List.replicate p.specFns.length ⟨0,[0],0⟩,h,
    p.specFns.map (fun g => Guarded.Search.origin g.params.length),
    ⟨p.specFns.map (Guarded.Search.body p h d limit),
      (published t).map (Guarded.Search.claim p h d limit)⟩⟩

def search (bs : List UInt8) (d limit : Nat) : Option Proposal := do
  let p ← Goal.Subset.readCore bs
  let t ← generate p
  let h ← Guarded.Search.table p d 0 p.specFns
  return assemble p t d limit h

def replay (bs : List UInt8) (b d : Nat) (z : Proposal) :=
  Combinations.verify bs z.scheme z.hints z.witnesses z.certificate b d

def verify (bs : List UInt8) (b d limit : Nat) := do
  let z ← search bs d limit
  replay bs b d z

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {b d limit : Nat} {z : Proposal}
    {h : Symbolic.Table} {i : Nat} {g : SpecFn}

theorem searched : search bs d limit = some z ↔
    ∃ q a j, decodeAll bs = some q ∧ generate q = some a ∧
      Guarded.Search.table q d 0 q.specFns = some j ∧ assemble q a d limit j = z := by
  simp only [search,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨q,read,a,made,j,computed,same⟩
    exact ⟨q,a,j,read,made,computed,same⟩
  rintro ⟨q,a,j,read,made,computed,same⟩
  exact ⟨q,read,a,made,j,computed,same⟩

theorem checked : verify bs b d limit = some (p,t) ↔
    ∃ z, search bs d limit = some z ∧ replay bs b d z = some (p,t) :=
  Option.bind_eq_some_iff

theorem inputs (pass : verify bs b d limit = some (p,t)) :
    ∃ h, decodeAll bs = some p ∧ generate p = some t ∧
      Guarded.Search.table p d 0 p.specFns = some h ∧
      replay bs b d (assemble p t d limit h) = some (p,t) := by
  obtain ⟨z,made,hit⟩ := checked.mp pass
  obtain ⟨q,a,j,read,generated,computed,rfl⟩ := searched.mp made
  have accepted := (Combinations.verified.mp hit).1
  obtain ⟨same,_,regen,_⟩ := Generated.Groups.accepted.mp (inspected.mp accepted).1
  rw [same] at read
  obtain rfl := Option.some.inj read
  rw [regen] at generated
  obtain rfl := Option.some.inj generated
  exact ⟨_,same,regen,computed,hit⟩

theorem correct (ok : verify bs b d limit = some (p,t)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Follows p m) ∧ AllGoals p t ∧ Discharged.Valid p t ∧
    Ranked.Correct p ∧
    (∀ m, Follows p m → @Cooperative.Network.Typed.Contracts.Correct m p) ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨z,_,hit⟩ := checked.mp ok
  obtain ⟨same,regen,model,_,_,_,goals,valid⟩ := Combinations.source hit
  exact ⟨same,regen,⟨_,model⟩,goals,valid,Combinations.correct hit⟩

theorem pinned (pass : verify bs b d limit = some (p,t)) (idx : p.specFns[i]? = some g) :
    ∃ f, Guarded.Search.fit p d i g.params.length = some f ∧
      ∀ {b' d' j z}, replay bs b' d' z = some (p,t) → z.hints[i]? = some j →
        f.bias = j.bias ∧ f.weights = Guarded.Search.coefficients g.params.length j.weights := by
  obtain ⟨h,_,_,sample,_⟩ := inputs pass
  obtain ⟨f,_,hit⟩ := Guarded.Search.index sample idx
  rw [Nat.zero_add] at hit
  refine ⟨f,hit,?_⟩
  intro b' d' j z ok row
  obtain ⟨_,_,model,laws,_⟩ := Combinations.source ok
  exact Guarded.Search.unique model laws idx row hit

#print axioms searched
#print axioms checked
#print axioms inputs
#print axioms correct
#print axioms pinned
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
