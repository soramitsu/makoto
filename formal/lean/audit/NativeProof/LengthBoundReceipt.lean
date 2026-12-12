import audit.NativeProof.EvidenceRoundtrip
import audit.NativeProof.BoundsReceipt

namespace NativeProof.LengthBoundReceipt
open RawGround EvidenceReplay

structure Index where
  binder : Nat
  value : Int
  nonnegative : Bool

def Index.holds (i : Index) (length : Int) : Prop :=
  (i.nonnegative = true → 0 ≤ i.value) ∧ i.value < length

instance (i : Index) (length : Int) : Decidable (i.holds length) :=
  inferInstanceAs (Decidable ((_ → _) ∧ _))

private def lengthVar : Raw → Option Nat
  | .app (.const "Makoto.Seq.len") [.var id] => some id
  | _ => none

def fact : Raw → Option (Nat × Int)
  | .infixOp .eq lhs (.int n) => (lengthVar lhs).map (fun id => (id,n))
  | _ => none

private def upper : Raw → Option Index
  | .infixOp .lt (.int i) rhs => (lengthVar rhs).map (fun id => ⟨id,i,false⟩)
  | _ => none

def index : Raw → Option Index
  | .infixOp .and (.infixOp .le (.int 0) (.int j)) rhs => do
    let i ← upper rhs
    guard (j == i.value)
    return { i with nonnegative := true }
  | t => upper t

def establish (p g : Raw) : Bool :=
  match fact p, index g with
  | some (id,n),some i => decide (id = i.binder ∧ i.holds n)
  | _,_ => false

def premise (p : Raw) (lengths : Nat → Int) : Prop :=
  match fact p with | some (id,n) => lengths id = n | none => False

def conclusion (g : Raw) (lengths : Nat → Int) : Prop :=
  match index g with | some i => i.holds (lengths i.binder) | none => False

theorem sound (p g : Raw) (ok : establish p g = true) (lengths : Nat → Int)
    (given : premise p lengths) : conclusion g lengths := by
  cases f : fact p with
  | none => simp [establish,f] at ok
  | some pair =>
    obtain ⟨id,n⟩ := pair
    cases t : index g with
    | none => simp [establish,f,t] at ok
    | some i =>
      have conditions : id = i.binder ∧ i.holds n := by simpa [establish,f,t] using ok
      have known : lengths id = n := by simpa [premise,f] using given
      rw [conditions.1] at known
      simpa [conclusion,t,known] using conditions.2

def certificate (e : Expected) : Cert := ⟨e,.bounds,[],[],[],[[1]],false⟩

def replay (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes) :=
  accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
    (MixedReceipt.invoke kernel fuel) e (establish p g) bytes

theorem verified (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes) (ok : replay p g kernel fuel e bytes = some ())
    (lengths : Nat → Int) (given : premise p lengths) : conclusion g lengths := by
  obtain ⟨_,_,h,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  exact sound p g (BoundsReceipt.selected _ _ _ h.regenerated).2 lengths given

theorem replay_one (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes) (proved : establish p g = true)
    (baseWidth : e.base.length = 32) (goalWidth : e.goal.length = 32)
    (fits : bytes.length ≤ EvidenceSource.byteLimit)
    (canonical : EvidenceWire.canonical (certificate e) = some bytes)
    (core : MixedReceipt.invoke kernel fuel [[-1]] [1] = true) :
    replay p g kernel fuel e bytes = some () := by
  have decoded := EvidenceRoundtrip.read_canonical (certificate e) bytes baseWidth goalWidth canonical
  have row : regen BoundsReceipt.route true (certificate e) = some [[[-1]]] := rfl
  have same : EvidenceSource.identityFields.all (matchesField (certificate e).toExpected e) = true := by
    simp [certificate,EvidenceSource.identityFields,matchesField]
  simp only [replay,accept,decoded,proved,guard,fits,if_true,pure,bind,Option.bind_some,same,
    canonical,beq_self_eq_true,row]
  change guard (MixedReceipt.invoke kernel fuel [[-1]] [1] && true = true) = some ()
  simp [guard]
  exact core

theorem rejected (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes) (refused : establish p g = false) :
    replay p g kernel fuel e bytes = none := by
  cases h : replay p g kernel fuel e bytes with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨_,_,w,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ h
    have contradiction := (BoundsReceipt.selected _ _ _ w.regenerated).2
    simp [refused] at contradiction

theorem appended (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes) (extra : UInt8)
    (canonical : EvidenceWire.canonical (certificate e) = some bytes) :
    replay p g kernel fuel e (bytes ++ [extra]) = none := by
  exact EvidenceRoundtrip.extended_rejected _ bytes [extra] (by simp) canonical _ _ _ e _

theorem append_rejected (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes) (extra : UInt8) (ok : replay p g kernel fuel e bytes = some ()) :
    replay p g kernel fuel e (bytes ++ [extra]) = none := by
  obtain ⟨c,_,w,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  exact EvidenceRoundtrip.extended_rejected c bytes [extra] (by simp) w.canonical _ _ _ e _

end NativeProof.LengthBoundReceipt
