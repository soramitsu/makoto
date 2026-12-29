import HostTaskCompletion
import HostFiniteMaskDecl
import HostFiniteDivDecl
import HostCodecDecl
import HostLedgerProof
import HostSearchRelease
import HostWorkspaceRelease
import HostPair
import HostFill
import HostFilesReserve
import HostCryptoReserve
import HostTlsReserve
import HostGateWhole

/-! One result type for complete decoded packages. A route selects
    which proof to try. It never supplies the decoded function table,
    the entry bounds or a replacement for the source postconditions. -/
namespace Makoto.S1.WindowsContracts
open Schema Raw Full HostLive StaticFlow HostReserve
set_option autoImplicit false
set_option maxHeartbeats 4000000

inductive Defined where
  | mask | divrem | codec | ledger | search | workspace

def Defined.complete : Defined → List UInt8 → Option Schema.Program
  | .mask => VC.Package.Mask.complete
  | .divrem => VC.Package.DivRem.complete
  | .codec => VC.Package.Codec.complete
  | .ledger => VC.Package.Ledger.complete
  | .search => VC.Package.Search.complete
  | .workspace => VC.Package.Workspace.complete

theorem Defined.certified {d : Defined} {bs : List UInt8} {p : Schema.Program}
    (ok : d.complete bs = some p) : VC.Package.Certified bs p := by
  cases d with
  | mask => exact VC.Package.Mask.certified ok
  | divrem => exact VC.Package.DivRem.certified ok
  | codec => exact VC.Package.Codec.certified ok
  | ledger => exact VC.Package.Ledger.certified ok
  | search => exact VC.Package.Search.certified ok
  | workspace => exact VC.Package.Workspace.certified ok

inductive Route where
  | gate | files | crypto | tls | heap | octet
  | defined (d : Defined)
  | arrays (proofs : List (List Goal.ArrayRecipe.Recipe))
  | scalar (rows : List (List Raw.Full.Goal.Cert.Bytes))

def passes (bs : List UInt8) : Route → Bool
  | .gate => GateRun.verify bs
  | .files => FilesRelease.verify bs
  | .crypto => CryptoRun.verifyBytes bs
  | .tls => TlsWhole.verify bs
  | .octet => bs == Raw.Full.Goal.Cert.Octet.core
  | .defined d => (d.complete bs).isSome
  | .heap => (WindowRows.decode bs).any StaticBox.Keep.accepts
  | .arrays proofs => (Goal.PairRows.verify bs proofs).isSome
  | .scalar rows => (Machine.VC.Finite.verifyFiles bs rows).isSome

def verify (bs : List UInt8) (route : Route) : Option Schema.Program := do
  guard (passes bs route)
  let p ← WindowRows.decode bs
  guard (Bridge.declarations p && GateRaw.Drive.bodyless p && Goal.Laws.modeled p id)
  return p

variable [m : Raw.Full.Goal.Meaning] {bs : List UInt8} {route : Route} {p : Schema.Program}

omit [Raw.Full.Goal.Meaning] in
theorem decoded (ok : verify bs route = some p) :
    Raw.decodeAll bs = some p ∧ passes bs route = true ∧
      Bridge.declarations p = true ∧ GateRaw.Drive.bodyless p = true ∧ Goal.Laws.modeled p id = true := by
  simp only [verify,WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
    Bool.and_eq_true] at ok ⊢
  obtain ⟨_,pass,_,read,_,⟨⟨heap,host⟩,model⟩,rfl⟩ := ok
  exact ⟨read,pass,heap,host,model⟩

omit [Raw.Full.Goal.Meaning] in
theorem modeled (ok : verify bs route = some p) : ∃ model, Goal.Follows p model :=
  Goal.Laws.existsMeaning (decoded ok).2.2.2.2

theorem goals (eqs : Goal.Follows p m) (ok : verify bs route = some p) : ∀ next, VC.Package.AllGoals p next := by
  obtain ⟨read,pass,decl,_⟩ := decoded ok
  have raw := Raw.represents read
  cases route with
  | gate =>
    obtain ⟨q,unique,_,_,_,good⟩ := GateRun.certified pass
    have same := (unique p).mp raw
    subst q
    exact fun n => (good.2.2 n).1
  | files =>
    obtain ⟨q,unique,good⟩ := FilesCover.reserveCorrect pass
    have same := (unique p).mp raw
    subst q
    exact fun n => (good n).1
  | crypto =>
    obtain ⟨q,unique,good⟩ := CryptoCover.reserveCorrect pass
    have same := (unique p).mp raw
    subst q
    exact fun n => (good n).1
  | tls =>
    obtain ⟨q,unique,good⟩ := TlsCover.reserveCorrect pass
    have same := (unique p).mp raw
    subst q
    exact fun n => (good n).1
  | octet =>
    have eq : bs = Raw.Full.Goal.Cert.Octet.core := by simpa only [passes,beq_iff_eq] using pass
    subst bs
    have same := (Machine.VC.Finite.octet.1 p).mp raw
    subst p
    exact fun n => (VC.Package.octet n).1
  | defined d =>
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
    obtain ⟨unique,_,good⟩ := Defined.certified (d := d) (bs := bs) (p := q) hit
    have same := (unique p).mp raw
    subst q
    exact fun n => ((good m eqs).2 n).1
  | heap =>
    have decodedHeap : WindowRows.decode bs = some p := by
      simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
    simp only [passes,decodedHeap,Option.any_some] at pass
    exact StaticBox.Keep.goals pass
  | arrays proofs =>
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
    obtain ⟨unique,_,good⟩ := Goal.PairRows.certified (bs := bs) (proofs := proofs) (p := q) hit
    have same := (unique p).mp raw
    subst q
    exact fun n => (good n).1
  | scalar rows =>
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
    have unique := (Machine.VC.Finite.certified (p := q) (bytes := bs) (rows := rows) hit).1
    have same := (unique p).mp raw
    subst q
    exact fun n => ((VC.Package.files hit decl).2 n).1

theorem arrayExamples {proofs : List (List Goal.ArrayRecipe.Recipe)}
    (ok : verify bs (.arrays proofs) = some p) : Goal.ExampleGoals.Scalar.Verified p := by
  obtain ⟨read,pass,_⟩ := decoded ok
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
  obtain ⟨unique,examples,_⟩ := Goal.PairRows.certified (bs := bs) (proofs := proofs) (p := q) hit
  have same := (unique p).mp (Raw.represents read)
  subst q
  exact examples

theorem declarations {d : Defined} (eqs : Goal.Follows p m) (ok : verify bs (.defined d) = some p) :
    VC.Package.Declarations p := by
  obtain ⟨read,pass,_⟩ := decoded ok
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
  obtain ⟨unique,_,good⟩ := Defined.certified (d := d) (bs := bs) (p := q) hit
  have same := (unique p).mp (Raw.represents read)
  subst q
  exact (good m eqs).1

theorem sound (eqs : Goal.Follows p m) (ok : verify bs route = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∀ n, VC.Depth.rows p n ∧ VC.Package.AllGoals p n ∧ VC.Package.Correct p n :=
  ⟨Raw.uniqueAt (decoded ok).1,fun n =>
    ⟨VC.Depth.necessary (goals eqs ok n),goals eqs ok n,VC.Package.equivalent.mp (goals eqs ok n)⟩⟩

open VC.Scheduled VC.Scheduled.Pair
variable {obs : HostBox.Obs} [DecidableEq (Payload obs)]
  {a b : VC.Input} {f g : Func}

theorem scheduled (eqs : Goal.Follows p m) (ok : verify bs route = some p)
    (left : Entry p f a) (right : Entry p g b) (pos : 0 < a.budget.depth) (room : 0 < b.budget.depth)
    (prior : List (Decision obs)) :
    Source.ends p obs a b (Source.accepts p f a true) (Source.accepts p g b true) prior :=
  Source.completePrefix (Source.scheduled (goals eqs ok) left right pos room).2.1 prior

theorem terminating (eqs : Goal.Follows p m) (ok : verify bs route = some p)
    (left : Entry p f a) (right : Entry p g b)
    (lt : f.mayDiverge = false) (rt : g.mayDiverge = false) :
    ∃ d t, ∀ z : Raw.Budget, 0 < z.depth → d ≤ z.depth → t ≤ z.steps →
      ∀ n m, VC.Bound.threshold z ≤ n → VC.Bound.threshold z ≤ m →
      let x := Source.funded a z n
      let y := Source.funded b z m
      ∀ prior : List (Decision obs), Source.ends p obs x y
        (Source.accepts p f x false) (Source.accepts p g y false) prior :=
  Source.fundedPair (goals eqs ok) left right lt rt

end Makoto.S1.WindowsContracts
