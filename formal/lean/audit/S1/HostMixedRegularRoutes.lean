import HostMixedRegularProofs

/-! The file, guarded and recipe checkers all produce the same
    body judgment. The heap fallback has no such proof here. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

open WindowsContracts
variable [m : Meaning] {p : Schema.Program} {bs : List UInt8}

theorem files {rs : List (List Cert.Bytes)}
    (ok : Machine.VC.Finite.verifyFiles bs rs = some p) : Verified p := by
  simp only [Machine.VC.Finite.verifyFiles,ExampleGoals.Scalar.verifyFiles,
    Raw.Full.Goal.Package.filesEq,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Static.guarded] at ok
  obtain ⟨_,⟨_,checked,_,_,rfl⟩,_,hosts,rfl⟩ := ok
  obtain ⟨_,calls,levels,all⟩ := Raw.Full.Goal.Package.checked checked
  exact ⟨⟨calls,levels,hosts⟩,all⟩

theorem arrays {rs : List (List ArrayRecipe.Recipe)}
    (ok : PairRows.verify bs rs = some p) : Verified p := by
  simp only [PairRows.verify,ArrayRecipe.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Static.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨_,_,_,_,_,_,_,⟨⟨calls,levels⟩,table⟩,_,⟨hosts,_⟩,rfl⟩,_,_,rfl⟩ := ok
  exact ⟨⟨calls,levels,hosts⟩,Raw.Full.Goal.Package.complete table⟩

def regularRoute : WindowsContracts.Route → Bool
  | .defined _ | .scalar _ | .arrays _ | .octet => true
  | _ => false

theorem regular {r : WindowsContracts.Route} (eqs : Raw.Full.Goal.Follows p m)
    (ok : Coverage.release bs r = some p) (supported : regularRoute r = true) :
    Verified p := by
  obtain ⟨dec,pass,_⟩ := decoded (Coverage.accepted ok).1
  cases r with
  | defined d =>
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
    cases ((Defined.certified (bs := bs) (d := d) (p := q) hit).1 p).mp (Raw.represents dec)
    exact defined eqs hit
  | arrays rows =>
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
    cases ((PairRows.certified (bs := bs) (proofs := rows) (p := q) hit).1 p).mp (Raw.represents dec)
    exact arrays hit
  | scalar rows =>
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp pass
    cases ((Machine.VC.Finite.certified (bytes := bs) (rows := rows) (p := q) hit).1 p).mp
      (Raw.represents dec)
    exact files hit
  | octet =>
    have same : bs = Cert.Octet.core := by simpa only [WindowsContracts.passes,beq_iff_eq] using pass
    subst bs
    obtain ⟨unique,calls,levels,all⟩ := Raw.Full.Goal.Package.checked Cert.Octet.packageAccepted
    cases (unique p).mp (Raw.represents dec)
    exact ⟨⟨calls,levels,rfl⟩,all⟩
  | _ => contradiction

#print axioms files
#print axioms arrays
#print axioms regular
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
