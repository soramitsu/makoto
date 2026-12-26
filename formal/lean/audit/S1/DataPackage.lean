import DataCertAlone

/-! An executable acceptance test on the decoded program and a finite table of
    evidence. No external function count, call graph or list of obligations is
    an input. Each row belongs to the function at the same index in Core.
    A signature without a body must have an empty row. -/
namespace Makoto.S1.Raw.Full.Goal.Package
open Schema NativeProof
set_option autoImplicit false

/-- An additional certificate route must prove this property before it can
    participate in a package proof. -/
structure Replay (α : Type) where
  check : α → Obligation → Bool
  sound : ∀ [Meaning] {p : Program} {a : α} {g : Obligation}, check a g = true → g.Valid p

def direct (k : DirectAffineGoal.Kernel) : Replay Cert.Certificate where
  check := fun c => c.covers k
  sound := fun ok => Cert.certified ok

variable {α : Type} (r : Replay α)

/-- In particular a missing proof at the end of a row cannot disappear in a zip. -/
def row : List α → List Obligation → Bool
  | [], [] => true
  | a::as, g::gs => r.check a g && row as gs
  | _, _ => false

def function (p : Program) (f : Func) (as : List α) : Bool :=
  if f.body.isSome then
    match goals p f with
    | some gs => row r as gs
    | none => false
  else as.isEmpty

def table (p : Program) (rows : List (List α)) : Bool :=
  decide (rows.length = p.fns.length) && p.fns.zipIdx.all fun (f,i) =>
    (rows[i]?).any (function r p f)

/-- Only hand back the program that was decoded and checked. The fuel controls
    decoding cost. The uniqueness theorem is independent of this choice. -/
def verifyAt (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (Calls.accepts handed p && layered p && table r p rows)
  return p

abbrev verify (bytes : List UInt8) := verifyAt r (bytes.length+1) bytes

theorem directRow {k : DirectAffineGoal.Kernel} (as : List Cert.Certificate) (gs : List Obligation) :
    row (direct k) as gs = Cert.coversAll k as gs := by
  induction as generalizing gs with
  | nil => cases gs <;> rfl
  | cons a as ih =>
    cases gs with
    | nil => rfl
    | cons g gs => simp only [row,direct,Cert.coversAll]; rw [← ih]; rfl

variable [Meaning] {r} {p : Program} {f : Func} {gs : List Obligation} {as : List α}
  {bytes : List UInt8} {rows : List (List α)} {fuel : Nat}

theorem valid (ok : row r as gs = true) : ∀ g ∈ gs, g.Valid p := by
  induction gs generalizing as with
  | nil => simp
  | cons g gs ih =>
    cases as with
    | nil => cases ok
    | cons a as =>
      simp only [row,Bool.and_eq_true] at ok
      intro x inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact r.sound ok.1
      · exact ih ok.2 x inside

theorem generated (body : f.body.isSome = true) (ok : function r p f as = true) :
    ∃ gs, goals p f = some gs ∧ ∀ g ∈ gs, g.Valid p := by
  simp only [function,body,ite_true] at ok
  cases made : goals p f with
  | none => simp [made] at ok
  | some gs => exact ⟨gs,rfl,valid (by simpa [made] using ok : row r as gs = true)⟩

theorem complete (ok : table r p rows = true) : Settled p := by
  intro i f index body
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr index
  simp only [table,Bool.and_eq_true] at ok
  have yes := List.all_eq_true.mp ok.2 (f,i) mem
  change (rows[i]?).any (function r p f) = true at yes
  cases found : rows[i]? with
  | none => simp [found] at yes
  | some as => exact generated body (by simpa [found] using yes : function r p f as = true)

/-- The conclusion identifies the canonical Core bytes uniquely, even when
    reading them needed more than the original decoder's 256 steps. -/
theorem checked (ok : verifyAt r fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Calls.accepts handed p = true ∧ layered p = true ∧ Settled p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  exact ⟨uniqueAt read,passed.1,passed.2.1,complete passed.2.2⟩

/-- For every stream of completed reads, safety at every budget and
    termination with sufficient resources for every total function. -/
def Correct (p : Program) : Prop :=
  ∀ (i : Nat) (f : Func) (code : Block) (args : List Value) (input : Calls.Oracle),
    p.fns[i]? = some f → f.body = some code → Static.Admissible p f args → Requires p f args →
    (∀ b n, (∃ out, Calls.enter p i args b n input = .success out ∧
        Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out input) ∨
      ∃ site ticks, Calls.enter p i args b n input = .rejected .limit site ticks) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ n, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < n →
        ∃ out, Calls.enter p i args b n input = .success out ∧
          Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out input)

theorem correctOfSettled (accepted : Calls.accepts handed p = true) (levels : layered p = true)
    (settled : Settled p) : Correct p := by
  refine fun i f code args input index body good pre => ⟨fun b n => ?_,fun finite => ?_⟩
  · have proved : Proved p := by
      intro j g here defined
      obtain ⟨gs,made,all⟩ := settled j g here defined
      exact ⟨gs,made,fun o inside _ => all o inside⟩
    have safe := safeCalls (b := b) (n := n) handedLend accepted proved index body good pre input
    cases result : Calls.enter p i args b n input with
    | rejected why site ticks =>
      rw [result] at safe
      have eq : why = .limit := safe
      exact .inr ⟨site,ticks,by rw [eq]⟩
    | success out =>
      rw [result] at safe
      exact .inl ⟨out,rfl,safe,Calls.ensured result⟩
  · obtain ⟨depth,steps,all⟩ := totalStack handedLend accepted settled (layeredSound levels) index body finite good pre input
    refine ⟨depth,steps,fun b deep long n fuel => ?_⟩
    obtain ⟨out,done,post⟩ := all b deep long n fuel
    exact ⟨out,done,post,Calls.ensured done⟩

/-- For this fragment a single success suffices. Nothing about the result of
    Ukehi, the table producer, or the Rust verifier is a premise. -/
theorem correct (ok : verifyAt r fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Correct p := by
  obtain ⟨unique,accepted,levels,settled⟩ := checked ok
  exact ⟨unique,correctOfSettled accepted levels settled⟩

#print axioms direct
#print axioms complete
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Package
