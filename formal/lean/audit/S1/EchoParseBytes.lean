import EchoParseOriginal

/-! Check the parser in a represented Core program. Keep the body and
    the list of obligations from that program. -/
namespace Makoto.S1.Raw.Full.Goal.EchoParse
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def check (p : Program) (i : Nat) : Bool :=
  EchoModel.check p && p.fns[i]?.any (enabled p i)

def verify (bs : List UInt8) (i : Nat) : Bool :=
  (EchoModel.decode bs).any fun p => check p i

theorem checked {bs : List UInt8} {i : Nat} (ok : verify bs i = true) :
    ∃ p f code gs, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧
      f.body = some code ∧ goals p f = some gs ∧ enabled p i f = true ∧
      (∃ m, Follows p m) ∧ ∀ m, Follows p m → EchoModel.Exact m := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨table,slot⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨f,atSlot,test⟩ := (Option.any_eq_true ..).mp slot
  have model : EchoModel.verify bs = true := by simp [EchoModel.verify,read,table]
  obtain ⟨q,repr,_,existsModel,allExact,_⟩ := EchoModel.sound model
  have decoded : decodeAll bs = some p := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (repr p).mp (represents decoded)
  subst q
  obtain ⟨code,gs,body,gen⟩ := ready test
  exact ⟨p,f,code,gs,repr,atSlot,body,gen,test,existsModel,allExact⟩

/-- For any accepted bytes there is a following meaning. Under every
    such meaning, validity of the goals for the decoded function implies
    its contract and the released port predicate on the original machine. -/
theorem fromBytes {bs : List UInt8} {i : Nat} (ok : verify bs i = true) :
    ∃ p f code gs, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧
      f.body = some code ∧ goals p f = some gs ∧ (∃ m, Follows p m) ∧
      ∀ [m : Meaning], Follows p m → (∀ g ∈ gs, g.Valid p) →
      ∀ xs, Bytes xs → xs.length < 2^64 → ∀ stream,
      ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
        ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
          ∃ out o, Calls.enter p i [input xs] b fuel stream = .success out ∧
            out.value = output o ∧ Makoto.S1.WindowsValues.returned xs o ∧
            (∀ n, o = some n → Data.inRange .U16 n = true) ∧
            Promises p f [input xs] out.memory.live.store out.value ∧
            Calls.Ensures p i [input xs] b fuel out stream := by
  obtain ⟨p,f,code,gs,repr,slot,body,gen,test,model,exactModel⟩ := checked ok
  refine ⟨p,f,code,gs,repr,slot,body,gen,model,?_⟩
  intro m eqs valid xs h size stream
  exact totalOriginal slot body test (exactModel m eqs) gen valid h size stream

#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.EchoParse
