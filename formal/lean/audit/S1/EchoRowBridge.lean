import EchoParseBytes
import EchoRowFacts

/-! Check the untrusted table against the parser's original obligations.
    Keep exactly the data read by Obligation.Valid. Compare constructor
    trees, including the names and types used in valuation lookups. -/
namespace Makoto.S1.Raw.Full.Goal.EchoRows
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Row where
  vars : List (Nat × Ty)
  hyps : List Term
  claim : Term
  deriving DecidableEq

def row (g : Obligation) : Row :=
  ⟨g.binders.map fun x => (x.id,x.ty),g.hyps,g.claim⟩

def chain {α : Type} (P : α → Prop) (Q : Prop) : List α → Prop
  | [] => Q
  | h::hs => P h → chain P Q hs

theorem unchain {α : Type} {P : α → Prop} {Q : Prop} {xs : List α}
    (h : chain P Q xs) (all : ∀ x ∈ xs, P x) : Q := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ih (h (all _ (by simp))) fun y hy => all y (by simp [hy])

def Proven (r : Row) : Prop :=
  ∀ (p : Program) [m : Meaning], EchoModel.Exact m → ∀ ρ : Valuation,
    chain (fun x => Fit p false x.2 (ρ (.free x.1 x.2)))
      (chain (fun h => h.holds p ρ) (r.claim.holds p ρ) r.hyps) r.vars

theorem valid {g : Obligation} (ok : Proven (row g)) {p : Program} [m : Meaning]
    (exactModel : EchoModel.Exact m) : g.Valid p := by
  intro ρ fit hyps
  refine unchain (unchain (ok p exactModel ρ) ?_) hyps
  intro pair mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact fit x h

def accepts (rows : List Row) (p : Program) (i : Nat) : Bool := Id.run do
  unless EchoParse.check p i do return false
  let some f := p.fns[i]? | return false
  let some gs := goals p f | return false
  return decide (gs.map row = rows)

def verify (rows : List Row) (bs : List UInt8) (i : Nat) : Bool :=
  (EchoModel.decode bs).any fun p => accepts rows p i

theorem accepted {p : Program} {i : Nat} {rows : List Row} (ok : accepts rows p i = true) :
    EchoParse.check p i = true ∧ ∀ f gs, p.fns[i]? = some f → goals p f = some gs →
      gs.map row = rows := by
  cases pass : EchoParse.check p i <;> simp [accepts,pass] at ok
  refine ⟨rfl,?_⟩
  intro f gs slot gen
  simpa [slot,gen] using ok

def Correct (bs : List UInt8) (i : Nat) : Prop :=
    ∃ p f code gs, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧
      f.body = some code ∧ goals p f = some gs ∧ (∃ m, Follows p m) ∧
      ∀ [m : Meaning], Follows p m → (∀ g ∈ gs, g.Valid p) ∧
        ∀ xs, EchoParse.Bytes xs → xs.length < 2^64 → ∀ stream,
        ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
          ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
            ∃ out o, Calls.enter p i [EchoParse.input xs] b fuel stream = .success out ∧
              out.value = EchoParse.output o ∧ Makoto.S1.WindowsValues.returned xs o ∧
              (∀ n, o = some n → Data.inRange .U16 n = true) ∧
              Promises p f [EchoParse.input xs] out.memory.live.store out.value ∧
              Calls.Ensures p i [EchoParse.input xs] b fuel out stream

/-- No external validity premise for the decoded obligations. The proof
    table supplies it once its contents match the generated rows. -/
theorem total {rows : List Row} (proofs : ∀ r ∈ rows, Proven r) {bs : List UInt8} {i : Nat}
    (ok : verify rows bs i = true) :
    Correct bs i := by
  obtain ⟨p,read,test⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨yes,table⟩ := accepted test
  have pass : EchoParse.verify bs i = true := (Option.any_eq_true ..).mpr ⟨p,read,yes⟩
  obtain ⟨q,f,code,gs,repr,slot,body,gen,enabled,model,exactModel⟩ := EchoParse.checked pass
  have decoded : decodeAll bs = some p := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (repr p).mp (represents decoded)
  subst q
  rw [← table f gs slot gen] at proofs
  refine ⟨p,f,code,gs,repr,slot,body,gen,model,?_⟩
  intro m eqs
  have all : ∀ g ∈ gs, g.Valid p := fun g h => valid (proofs _ (List.mem_map_of_mem h)) (exactModel m eqs)
  refine ⟨all,?_⟩
  intro xs bytes size stream
  exact EchoParse.totalOriginal slot body enabled (exactModel m eqs) gen all bytes size stream

#print axioms total
end Makoto.S1.Raw.Full.Goal.EchoRows
