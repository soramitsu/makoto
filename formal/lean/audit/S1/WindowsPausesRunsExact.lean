import WindowsPausesRunInput
import WindowsPausesVerify

/-! Optional seed witnesses for the complete set of launch outcomes.
    The grant has one order per possible first worker position. A
    refusal uses no worker. Each candidate must replay at both cursors
    and every actual schedule must give one of the candidates. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
open Invocation (Report Request Final)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Outcome := List Bool × List Nat

def project (z : Final) : Outcome := (z.bits,z.order)

def alternatives (k : Nat) (a : Report) : List Outcome :=
  ([false],List.replicate (Declined.replies false [] a.no.out).length 1) ::
    (orders k a.yes).map (fun xs => ([true],xs))

def exactOrders (k : Nat) (bs : List UInt8) (q : Request) (seeds : List Seed) :
    Option Report := do
  let a ← translate k bs q
  let (_,_,items) ← Draws.exactSet bs q.depth q.budget q.codes q.fuel
    (script k a.yes a.no) project seeds
  guard (0 < (workerTape a.yes).length ∧ items.Perm (alternatives k a))
  return a

variable {k : Nat} {bs : List UInt8} {q : Request} {a : Report} {seeds : List Seed}

theorem orderFacts (ok : exactOrders k bs q seeds = some a) :
    translate k bs q = some a ∧
    Runs k a.core a.entry q.budget q.codes q.fuel a.yes a.no ∧
    (alternatives k a).length = k+2 ∧ (alternatives k a).Nodup ∧
    ∃ items, Draws.exactSet bs q.depth q.budget q.codes q.fuel (script k a.yes a.no)
      project seeds = some (a.core,a.entry,items) ∧ items.Perm (alternatives k a) := by
  simp only [exactOrders,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨a,ran,p,i,items,test,_,⟨active,perm⟩,rfl⟩ := ok
  have h := reconstructed ran
  obtain ⟨base,root,_⟩ := Draws.exactChecked test
  obtain ⟨unique,entry,_⟩ := evaluated h.ran
  have same := (unique p).mp ((base p).mpr rfl)
  subst p
  cases Option.some.inj (entry.symm.trans root)
  obtain ⟨len,distinct⟩ := candidates active k
  refine ⟨ran,allRuns h.scan h.cover h.observedAll,?_,?_,items,test,perm⟩
  · simp only [alternatives,List.length_cons,List.length_map,len]
  simp only [alternatives,List.nodup_cons]
  refine ⟨by simp,?_⟩
  apply List.pairwise_map.mpr
  exact distinct.imp (fun ne eq => ne (congrArg Prod.snd eq))

theorem orderDistinct (ok : exactOrders k bs q seeds = some a) :
    ((alternatives k a).map Prod.snd).Nodup := by
  simp only [exactOrders,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨a,_,_,_,_,_,_,⟨active,_⟩,rfl⟩ := ok
  simp only [alternatives,List.map_cons,List.map_map,Function.comp_def,List.nodup_cons]
  rw [show (fun x : List Nat => x) = id from rfl,List.map_id]
  refine ⟨?_,(candidates active k).2⟩
  intro hit
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
  have two : 2 ∈ turns k a.yes j := by simp [turns,List.mem_replicate,Nat.ne_of_gt active]
  rw [eq] at two
  simp at two

def Plays (k : Nat) (q : Request) (a : Report) (item : Outcome)
    (seed : Seed) (alloc : Nat → Bool) (n : Nat) : Prop :=
  let data := script k a.yes a.no
  ∃ z, Draws.play Raw.machine a.core q.budget q.codes q.fuel data
      (initial Raw.machine a.core a.entry seed) alloc n = some z ∧
    Draws.play Raw.source a.core q.budget q.codes q.fuel data
      (initial Raw.source a.core a.entry seed) alloc n = some (Draws.sourceLeaf Raw.machine z) ∧
    project (Draws.erase z) = item

theorem exactIff (ok : exactOrders k bs q seeds = some a) (item : Outcome) :
    item ∈ alternatives k a ↔ ∃ seed alloc n, Plays k q a item seed alloc n := by
  obtain ⟨_,_,_,_,items,test,perm⟩ := orderFacts ok
  exact perm.mem_iff.symm.trans (Draws.realizable test item)

theorem seedIff (ok : exactOrders k bs q seeds = some a) (item : Outcome) :
    item ∈ alternatives k a ↔ ∃ seed ∈ seeds,
      Plays k q a item seed (Draws.fromBits item.1) 0 := by
  constructor
  · intro mem
    obtain ⟨_,_,_,_,items,test,perm⟩ := orderFacts ok
    obtain ⟨_,_,_,zs,_,rfl,real⟩ := Draws.exactChecked test
    obtain ⟨z,inTree,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
    obtain ⟨seed,here,hit⟩ := real z inTree
    unfold Draws.witness at hit
    split at hit
    · rename_i leaf played
      have src := Draws.sourcePlay played
      rw [Network.start] at src
      exact ⟨seed,here,leaf,played,src,of_decide_eq_true hit⟩
    · contradiction
  · rintro ⟨seed,_,hit⟩
    exact (exactIff ok item).mpr ⟨seed,_,_,hit⟩

#print axioms orderFacts
#print axioms orderDistinct
#print axioms exactIff
#print axioms seedIff
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
