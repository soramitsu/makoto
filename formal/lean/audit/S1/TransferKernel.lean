import DataPackageFiles

/-! Evidence for the Windows transfer release. The scheduler hint and
    integer limits here coincide with Package.fromFile. Comparison of
    calls permits sharing proofs across equal nonzero branches. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Transfer
open Schema NativeProof
open EvidenceReplay (Weights Matrix)
set_option autoImplicit false

structure Receipt where
  item : Item
  base : Bytes
  bytes : Bytes
  width : Nat

private def stop (width : Nat) (ws : List Weights) (ms : Prefix.Marks) : Bool :=
  ws.any fun w =>
    if w.length != ms.length then false else
    let terms := ms.zip w
    let column := fun (i : Nat) => terms.foldl (fun (s : Int) (m,z) =>
      if z = 0 then s else s + z.toNat * (if m.2 then m.1 i else (if i = 0 then -1 else 0) - m.1 i)) 0
    column 0 < 0 && (List.range width).all fun i => column (i+1) == 0

def Receipt.certificate (x : Receipt) : Certificate :=
  let endAt := stop (x.width+1) x.item.weights
  { x.item.certificate id x.base x.bytes with
    fuel := 16384, kernelFuel := 300000, hints := ⟨endAt, fun _ => endAt, fun _ => false⟩ }

def Receipt.packed (x : Receipt) : Option (List Matrix) :=
  (quickRows x.item.question 32 x.certificate.hints 16384).bind fun y => MixedReceipt.pack y.1 y.2

structure Receipt.Good (x : Receipt) : Prop where
  encoded : EvidenceWire.canonical (direct (x.item.expected x.base) x.item.weights) = some x.bytes
  base : x.base.length = 32
  goal : x.item.goal.length = 32
  rows : x.packed = some x.item.matrices
  some' : x.item.matrices ≠ []
  count : x.item.matrices.length = x.item.weights.length
  calls : ∀ y ∈ x.item.matrices.zip x.item.weights, MixedReceipt.invoke Steps.checker 300000 y.1 y.2 = true

theorem via {m b : Matrix} {w : Weights}
    (same : HostMatrixSource.build m w = HostMatrixSource.build b (List.replicate b.length 1))
    (ok : MixedReceipt.invoke Steps.checker 300000 b (List.replicate b.length 1) = true) :
    MixedReceipt.invoke Steps.checker 300000 m w = true := by
  unfold MixedReceipt.invoke
  rw [same]
  exact ok

def ask (g : Obligation) := (g.binders.length,question id (fun _ => true) 32 g)
def Receipt.asked (x : Receipt) := (x.width,some x.item.question)

theorem file [Meaning] {x : Receipt} {g : Obligation} (good : x.Good) (same : ask g = x.asked) :
    Package.files.check x.bytes g = true := by
  obtain ⟨width,made⟩ := Prod.mk.inj same
  have read := EvidenceRoundtrip.read_canonical (direct (x.item.expected x.base) x.item.weights)
    x.bytes good.base good.goal good.encoded
  have loaded : Package.fromFile x.bytes g = some (false, x.certificate) := by
    unfold Package.fromFile
    rw [read]
    simp only [width]
    rfl
  have ok : x.certificate.replay Steps.checker x.item.question = some () :=
    replays (ws := x.item.weights) (ms := x.item.matrices) good.encoded good.base good.goal
      good.rows good.some' good.count fun m w inside => good.calls (m,w) inside
  simp only [Package.files,loaded]
  exact covered made ok

theorem row [Meaning] {xs : List Receipt} {gs : List Obligation}
    (good : ∀ x ∈ xs, x.Good) (same : gs.map ask = xs.map Receipt.asked) :
    Package.row Package.files (xs.map Receipt.bytes) gs = true := by
  induction xs generalizing gs with
  | nil => cases gs <;> first | rfl | cases same
  | cons x xs ih =>
    cases gs with
    | nil => cases same
    | cons g gs =>
      simp only [List.map_cons,List.cons.injEq] at same
      exact Bool.and_eq_true_iff.mpr ⟨file (good x (.head _)) same.1,
        ih (fun y inside => good y (.tail _ inside)) same.2⟩

theorem function [Meaning] {p : Program} {f : Func} {xs : List Receipt}
    (body : f.body.isSome = true) (good : ∀ x ∈ xs, x.Good)
    (asked : ∃ gs, goals p f = some gs ∧ gs.map ask = xs.map Receipt.asked) :
    Package.function Package.files p f (xs.map Receipt.bytes) = true := by
  obtain ⟨gs,made,same⟩ := asked
  simp only [Package.function,body,ite_true,made]
  exact row good same

#print axioms function
end Makoto.S1.Raw.Full.Goal.Cert.Transfer
