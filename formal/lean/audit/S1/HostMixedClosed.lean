import HostMixedDeclaredBasis

/-! The fourteen non-heap release routes provide all of the preceding
    premises. In particular, the six defined releases also retain every
    local instantiation of a lemma in their ordered function lists. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def eligible : WindowsContracts.Route → Bool
  | .heap => false
  | _ => true

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {r : WindowsContracts.Route}

theorem supplied [m : Meaning] (ok : Coverage.release bs r = some p)
    (selected : eligible r = true) (eqs : Raw.Full.Goal.Follows p m) : Functions p := by
  by_cases standard : regularRoute r = true
  · exact functions (regular eqs ok standard).body
  cases r with
  | gate => exact ServiceRows.functions (kind := .gate) ok eqs
  | files => exact ServiceRows.functions (kind := .files) ok eqs
  | crypto => exact ServiceRows.functions (kind := .crypto) ok eqs
  | tls => exact ServiceRows.functions (kind := .tls) ok eqs
  | heap => contradiction
  | _ => exact False.elim (standard rfl)

theorem basis (ok : Coverage.release bs r = some p) : Basis p := by
  have pass := (Coverage.accepted ok).1
  have model := WindowsContracts.modeled pass
  obtain ⟨m,eqs⟩ := model
  refine ⟨⟨m,eqs⟩,?_,(WindowsContracts.decoded pass).2.2.1,?_⟩
  · intro e mem
    obtain ⟨q,generated,_⟩ := (Coverage.completeDeclarations eqs ok).2.2 e mem
    exact ⟨q,generated⟩
  by_cases standard : regularRoute r = true
  · exact Or.inl (ready (regular eqs ok standard))
  exact Or.inr fun other h => WindowsContracts.goals h pass

theorem inventory (ok : Coverage.release bs r = some p) (selected : eligible r = true) :
    ∃ t, generate p = some t ∧ Valid p t := by
  have proof (m : Meaning) (eqs : Raw.Full.Goal.Follows p m) : ∃ t, @Ordered m p t :=
    build (supplied ok selected eqs) (Coverage.completeDeclarations eqs ok).transcript
  obtain ⟨m,eqs⟩ := (basis ok).model
  obtain ⟨t,h⟩ := proof m eqs
  have made := h.generated
  refine ⟨t,made,fun other laws => ?_⟩
  obtain ⟨_,valid⟩ := proof other laws
  cases Option.some.inj (made.symm.trans valid.generated)
  exact valid

def read (bs : List UInt8) (r : WindowsContracts.Route) : Option (Schema.Program × Packet) := do
  guard (eligible r)
  let p ← Coverage.release bs r
  let t ← generate p
  return (p,t)

theorem bytes : read bs r = some (p,t) ↔
    eligible r = true ∧ Coverage.release bs r = some p ∧ generate p = some t := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,selected,_,ok,_,made,rfl,rfl⟩
    exact ⟨selected,ok,made⟩
  exact fun ⟨selected,ok,made⟩ => ⟨(),selected,p,ok,t,made,rfl,rfl⟩

theorem fromRelease (ok : read bs r = some (p,t)) :
    Valid p t ∧ HostReserve.VC.Package.Certified bs p ∧
      ∀ drivers, Coverage.Obligations p drivers ∧ Coverage.Certified bs p drivers ∧
        Transcript.Obligations p drivers ∧ Transcript.Certified bs p drivers := by
  obtain ⟨selected,release,generated⟩ := bytes.mp ok
  obtain ⟨_,same,valid⟩ := inventory release selected
  cases Option.some.inj (same.symm.trans generated)
  have dec := (WindowsContracts.decoded (Coverage.accepted release).1).1
  exact ⟨valid,certified dec (basis release) valid,complete dec (basis release) valid⟩

#print axioms supplied
#print axioms basis
#print axioms inventory
#print axioms bytes
#print axioms fromRelease
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
