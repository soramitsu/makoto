import audit.NativeProof.EvidenceRoundtrip
import audit.NativeProof.PrunedReceiptData
import audit.NativeProof.ScopedEqualityCases

namespace NativeProof.PrunedReceipt.Cases
open EvidenceReplay RawGround

def hints : Scheduler.Hints := ⟨fun _ => false,fun _ _ => false,fun _ => false⟩
def ds (two : Bool) : List MixedDeclarations.Decl := ((List.range (if two then 4 else 3)).map (fun i => (i,.int)))
def claim (minimum : Int) : Raw := .infixOp .ge (.infixOp .add (.var 0) (.var 1)) (.int minimum)
def choice (v : Nat) : Raw := .infixOp .or (.infixOp .eq (.var v) (.int 3)) (.infixOp .eq (.var v) (.int 5))
def premises (two : Bool) : List Raw :=
  [.infixOp .ge (.var 0) (.int 0),.infixOp .ge (.var 1) (.int 0),choice 2] ++ if two then [choice 3] else []

def prepared (minimum : Int) (two : Bool) (cs : List Nat) :=
  prepare (ds two) (claim minimum) (premises two) 16 cs hints 1024

def materialize (rows : Option (Nat × Branches)) := rows.map fun (w,bs) =>
  bs.map (fun (rs : List Row) => rs.map (fun row => (List.range (w+1)).map row))

def emptyRoot (cs : List Nat) := prepare [] (.prop true) [] 8 cs hints 64

def certificate (ws : List Weights) (cs : List (BitVec 32)) : Cert :=
  {profile := EvidenceSource.profile, base := List.replicate 32 0, id := "cut", goal := List.replicate 32 1,
   translation := .pruned,parts := [],cuts := cs,steps := [],weights := ws}

def replay (minimum : Int) (c : Cert) (bytes : Bytes) :=
  replaySource (ds false) (claim minimum) (premises false) 16 hints 1024 ScopedEquality.Cases.kernel 8192
    (fun _ => some c) c.toExpected bytes

def replayObserved (c : Cert) (bytes : Bytes) :=
  replaySource Data.preparedDs Data.preparedClaim Data.preparedHyps 16 hints 1024 ScopedEquality.Cases.kernel 8192
    EvidenceRead.read c.toExpected bytes

/-- The production one-cut example has these three signed rows, in this
order. Replay the three selected weights through the audited Core programs. -/
def actualRows : Branches := Data.rows.map (List.map Prefix.rowOf)

set_option maxRecDepth 16384 in
theorem checked_matrix : MixedReceipt.check ScopedEquality.Cases.kernel 8192 3 actualRows Data.weights = true := by
  decide +kernel

theorem inconsistent_roots :
    (SchedulerPruned.beginReplay [] [(0,true),(0,false)] [] hints 0 4).isSome ∧
    (SchedulerPruned.beginReplay [] [(0,true),(0,false)] [1] hints 0 4).isNone := by decide

set_option maxRecDepth 8192 in
theorem invalid_ordinals :
    SchedulerPruned.ordered [0] = false ∧ SchedulerPruned.ordered [1,1] = false ∧
    SchedulerPruned.ordered [2,1] = false ∧ SchedulerPruned.ordered (List.range' 1 129) = false := by decide

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem prepared_one_cut :
    prepare Data.preparedDs Data.preparedClaim Data.preparedHyps 16 [1] hints 1024 = some (3,actualRows) := by
  cbv

set_option maxRecDepth 32000 in
/-- The canonical bytes built from the observed Rust cuts and weights pass
the same ordered host check as the independently replayed matrix. -/
theorem observed_receipt :
    let c := certificate Data.weights [1]
    replayObserved c (EvidenceWire.render c) = some () := by
  dsimp only
  let c := certificate Data.weights [1]
  have serialized : EvidenceWire.canonical c = some (EvidenceWire.render c) := by decide +kernel
  have decoded := EvidenceRoundtrip.read_canonical c _ rfl rfl serialized
  exact checked_replay _ _ _ _ _ _ _ _ _ _ _ decoded serialized rfl rfl rfl
    (by decide) 3 actualRows prepared_one_cut checked_matrix

end NativeProof.PrunedReceipt.Cases
