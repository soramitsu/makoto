import EchoSelection

/-! The three nullary test callers in the call-closed Echo selection.
    Entry into the original decoded program needs no argument or contract
    premise. Nonempty argument lists are refused before any instruction. -/
namespace Makoto.S1.Raw.Full.Goal.EchoTestEntries
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def callers : List Nat := [11,12,19]

def signature (i : Nat) (f : Func) : Bool :=
  f.name.modName == (if i = 19 then "echo" else "main") && !f.name.name.isEmpty &&
    !f.isPublic && !f.inlineAlways && !f.clearRegisters &&
    f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty &&
    f.intrinsic.isNone && f.effects.isEmpty && f.ensures.isEmpty && f.body.isSome &&
    (f.test && f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Unit) && !f.mayDiverge)

def declarations (p : Program) : Bool :=
  p.package == "echo" && callers.all fun i => p.fns[i]?.any (signature i)

def verify (bs : List UInt8) : Bool :=
  (Subset.readCore bs).any fun p => declarations p && EchoSelection.check p

variable {p : Program} {i : Nat} {f : Func} {code : Block} {args : List Value}

theorem nullary (params : f.params = []) :
    Static.Admissible p f args ↔ args = [] := by
  constructor
  · intro h
    have length := h.count
    simpa [params] using length
  · intro h
    subst args
    exact ⟨by simp [params],by simp,by simp,by simp⟩

theorem emptyPre [Meaning] (pre : f.requires = []) : Requires p f [] := by
  simp [Requires,Within,pre]

theorem rejects (slot : p.fns[i]? = some f) (params : f.params = [])
    (extra : args ≠ []) (b : Budget) (room : 0 < b.depth) (fuel : Nat)
    (stream : Calls.Oracle) :
    Calls.enter p i args b fuel stream = .rejected .invalid 0 0 := by
  have refused : Calls.prepare p f args = none := by
    cases args with
    | nil => contradiction
    | cons x xs => simp [Calls.prepare,init,params,guard]
  unfold Calls.enter
  rw [if_neg (Nat.ne_of_gt room),slot]
  cases beginAt machine p i <;> simp [refused]

theorem unitResult {b : Budget} {fuel : Nat} {out : Calls.Good} {stream : Calls.Oracle}
    (slot : p.fns[i]? = some f) (ret : f.ret = .Unit)
    (done : Calls.Ensures p i [] b fuel out stream) : out.value = Full.unit := by
  obtain ⟨g,_,_,_,began,_,_,_,_,_,fit,_⟩ := done
  have same := began.2.1
  rw [slot] at same
  cases same
  rw [ret] at fit
  generalize out.value = v at fit ⊢
  cases Static.fitsHas fit with
  | gap bad => contradiction
  | unit => rfl

def Runs (p : Program) (i : Nat) (code : Block) : Prop :=
  ∀ stream : Calls.Oracle, ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
    ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
      ∃ out, Calls.enter p i [] b fuel stream = .success out ∧
        out.value = Full.unit ∧ Calls.Ensures p i [] b fuel out stream

def Entry (p : Program) (i : Nat) : Prop :=
  ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧ signature i f = true ∧
    f.test = true ∧ f.params = [] ∧ f.requires = [] ∧ f.ret = .Unit ∧ f.mayDiverge = false ∧
    Runs p i code ∧
    ∀ args, args ≠ [] → ∀ b : Budget, 0 < b.depth → ∀ fuel stream,
      Calls.enter p i args b fuel stream = .rejected .invalid 0 0

theorem entry [m : Meaning] (correct : Subset.Correct p EchoSelection.slots.contains)
    (declared : declarations p = true) (member : i ∈ callers) : Entry p i := by
  have included : ∀ j ∈ callers, j ∈ EchoSelection.slots := by decide
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp declared).2 i member
  obtain ⟨g,found,shape⟩ := (Option.any_eq_true ..).mp test
  have names := (Bool.and_eq_true_iff.mp shape).2
  simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,Bool.not_eq_true'] at names
  obtain ⟨⟨⟨⟨mark,params⟩,pre⟩,ret⟩,finite⟩ := names
  have body := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2
  obtain ⟨xs,code⟩ := Option.isSome_iff_exists.mp body
  refine ⟨g,xs,found,code,shape,mark,params,pre,ret,finite,?_,
    fun _ extra => rejects found params extra⟩
  intro stream
  obtain ⟨d,t,runs⟩ := correct i (List.contains_iff_mem.mpr (included i member)) g xs
    found code finite [] ((nullary params).mpr rfl) (emptyPre pre) stream
  refine ⟨d,t,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,done,_,post⟩ := runs b deep long fuel enough
  exact ⟨out,done,unitResult found ret post,post⟩

theorem certified {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ p.package = "echo" ∧ (∃ m, Follows p m) ∧
      (∀ [m : Meaning], Follows p m → Subset.AllGoals p EchoSelection.slots.contains) ∧
      ∀ i ∈ callers, Entry p i := by
  obtain ⟨p,read,both⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨declared,pass⟩ := Bool.and_eq_true_iff.mp both
  have selected : EchoSelection.verify bs = true := (Option.any_eq_true ..).mpr ⟨p,read,pass⟩
  obtain ⟨q,repr,_,_,⟨m,model⟩,proved⟩ := EchoSelection.certified selected
  rw [Subset.readExact] at read
  have same := (repr p).mp (represents read)
  subst q
  refine ⟨p,repr,eq_of_beq (Bool.and_eq_true_iff.mp declared).1,⟨m,model⟩,
    by intro m' eqs; exact (proved eqs).1,fun i mem => ?_⟩
  exact entry (proved model).2 declared mem

#print axioms rejects
#print axioms entry
#print axioms certified
end Makoto.S1.Raw.Full.Goal.EchoTestEntries
