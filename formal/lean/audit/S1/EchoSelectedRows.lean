import EchoRowBridge
import DataSubsetProof

/-! A row table may certify any self-contained, terminating Echo function.
    Compare the full ordered projection used by Obligation.Valid before
    lifting the row proofs to execution in the unmodified Core. -/
namespace Makoto.S1.Raw.Full.Goal.EchoRows
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def selected (rows : List Row) (p : Program) (i : Nat) : Bool :=
  EchoModel.check p && Subset.check p [i].contains &&
    p.fns[i]?.any fun f => f.body.isSome && !f.mayDiverge &&
      (goals p f).any fun gs => decide (gs.map row = rows)

def verifySelected (rows : List Row) (bs : List UInt8) (i : Nat) : Bool :=
  (EchoModel.decode bs).any fun p => selected rows p i

def Executable (bs : List UInt8) (i : Nat) (rows : List Row) : Prop :=
  ∃ p f code gs, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧
    f.body = some code ∧ f.mayDiverge = false ∧ goals p f = some gs ∧
    gs.map row = rows ∧ (∃ m, Follows p m) ∧
    ∀ [m : Meaning], Follows p m →
      (∀ g ∈ gs, g.Valid p) ∧ Subset.Correct p [i].contains

theorem executable {rows : List Row} (proofs : ∀ r ∈ rows, Proven r) {bs : List UInt8} {i : Nat}
    (ok : verifySelected rows bs i = true) : Executable bs i rows := by
  obtain ⟨p,read,test⟩ := (Option.any_eq_true ..).mp ok
  simp only [selected,Bool.and_eq_true,Option.any_eq_true,Bool.not_eq_true',
    Option.isSome_iff_exists,decide_eq_true_eq] at test
  obtain ⟨⟨model,selection⟩,f,slot,⟨⟨code,body⟩,finite⟩,gs,gen,matched⟩ := test
  have pass : EchoModel.verify bs = true := (Option.any_eq_true ..).mpr ⟨p,read,model⟩
  obtain ⟨q,repr,_,existsModel,exactModel,_⟩ := EchoModel.sound pass
  have decoded : decodeAll bs = some p := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (repr p).mp (represents decoded)
  subst q
  refine ⟨p,f,code,gs,repr,slot,body,finite,gen,matched,existsModel,?_⟩
  intro m eqs
  rw [← matched] at proofs
  have sound : ∀ g ∈ gs, g.Valid p :=
    fun g mem => valid (proofs _ (List.mem_map_of_mem mem)) (exactModel m eqs)
  refine ⟨sound,Subset.correct selection ?_⟩
  intro j keep g hs atSlot _ generated
  have same : j = i := by simpa using keep
  subst j
  rw [slot] at atSlot
  cases atSlot
  rw [gen] at generated
  cases generated
  exact sound

#print axioms executable
end Makoto.S1.Raw.Full.Goal.EchoRows
