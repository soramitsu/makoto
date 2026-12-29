import HostMixedTlsTable

/-! Use the same question priority for every service. A present body
    needs a successful list even if its list of questions is empty.
    No facts about the provider implementation enter this comparison. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

inductive Service where
  | gate | files | crypto | tls | echo
  deriving DecidableEq

def Service.route : Service → Route
  | .gate => .ordinary .gate
  | .files => .ordinary .files
  | .crypto => .ordinary .crypto
  | .tls => .ordinary .tls
  | .echo => .parent

variable {p : Schema.Program} {bs : List UInt8} {i : Nat} {f g : Func}
    {rs : List Obligation} {kind : Service}

def Functions [Meaning] (p : Schema.Program) : Prop :=
  ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true →
    ∃ rs, EchoProgram.picked p f = some rs ∧ Wrapper.AllGoals p rs

variable [m : Meaning]

theorem direct (slot : p.fns[i]? = some f) (source : p.fns[i]? = some g)
    (gen : HostQuestions.goals p g = some rs) (good : Wrapper.AllGoals p rs) :
    ∃ rows, EchoProgram.picked p f = some rows ∧ Wrapper.AllGoals p rows := by
  cases Option.some.inj (slot.symm.trans source)
  exact ⟨_,by simp only [EchoProgram.picked,gen],good⟩

theorem sorted (slot : p.fns[i]? = some f) (source : p.fns[i]? = some g)
    (gen : HostQuestions.goals p g = some (rs.mergeSort Obligation.before))
    (good : Wrapper.AllGoals p rs) :
    ∃ rows, EchoProgram.picked p f = some rows ∧ Wrapper.AllGoals p rows :=
  direct slot source gen fun x mem => good x ((List.mergeSort_perm _ _).mem_iff.mp mem)

theorem gate (ok : GateRun.verify bs = true) (read : Raw.decodeAll bs = some p) :
    Functions p := by
  obtain ⟨_,same,cover,rows,_,_⟩ := GateRun.certified ok
  cases (same p).mp (Raw.represents read)
  obtain ⟨q,decoded,pass⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  have decode : Raw.decodeAll bs = some q := by
    simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using decoded
  cases Option.some.inj (read.symm.trans decode)
  obtain ⟨test,predicate⟩ := Bool.and_eq_true_iff.mp
    (show GateHelpers.verify _ = true from (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp pass).1).2)
  intro i f slot body
  obtain ⟨_,code⟩ := Option.isSome_iff_exists.mp body
  rcases cover.bodies i f _ slot code with rfl|rfl|rfl|rfl
  · obtain ⟨_,source,gen⟩ := rows.draw
    exact direct slot source gen rows.valid
  · obtain ⟨_,source,gen⟩ := rows.entry
    exact direct slot source gen (by intro _ h;contradiction)
  · obtain ⟨_,_,_,helper⟩ := GateHelpers.verified test
    exact direct slot helper.fn helper.host helper.all
  · obtain ⟨_,_,_,helper⟩ := GateHelpers.verified predicate
    exact direct slot helper.fn helper.host helper.all

theorem files (ok : FilesRelease.verify bs = true) (read : Raw.decodeAll bs = some p) :
    Functions p := by
  obtain ⟨_,same,cover,bundle,_⟩ := FilesRelease.certified ok
  cases (same p).mp (Raw.represents read)
  intro i f slot body
  obtain ⟨_,code⟩ := Option.isSome_iff_exists.mp body
  rcases cover.bodies i f _ slot code with rfl|rfl|rfl
  · obtain ⟨g,_,_,proof⟩ := bundle.main.files.leaf
    have leaf := @proof m
    exact direct slot leaf.fn (HostQuestions.retains _ g leaf.generated) leaf.valid
  · obtain ⟨_,_,_,worker⟩ := bundle.main.files.caller
    exact sorted slot worker.fn worker.ordered worker.valid
  · obtain ⟨_,_,_,main⟩ := bundle.main.caller
    exact sorted slot main.fn main.ordered main.valid

theorem crypto (ok : CryptoRun.verifyBytes bs = true) (read : Raw.decodeAll bs = some p) :
    Functions p := by
  obtain ⟨_,same,cover,bundle,_⟩ := CryptoRun.certified ok
  cases (same p).mp (Raw.represents read)
  intro i f slot body
  obtain ⟨_,code⟩ := Option.isSome_iff_exists.mp body
  rcases cover.bodies i f _ slot code with rfl|rfl|rfl|rfl
  · obtain ⟨_,_,_,vectors⟩ := bundle.vectors.vectors
    exact sorted slot vectors.fn vectors.ordered vectors.valid
  · obtain ⟨_,_,_,sign⟩ := bundle.sign.caller
    exact sorted slot sign.fn sign.ordered sign.valid
  · obtain ⟨_,_,_,leaf⟩ := bundle.sign.leaf
    exact sorted slot leaf.fn leaf.ordered leaf.valid
  · obtain ⟨_,_,_,main⟩ := bundle.vectors.main
    exact sorted slot main.fn main.ordered main.valid

theorem tls (ok : release bs (.ordinary .tls) = some p) : Functions p := by
  obtain ⟨_,packet⟩ := (Tls.released ok).2.1
  intro i f slot body
  obtain ⟨gs,inside,gen⟩ := (packet.exactBodies _ _ slot).mp body
  exact direct slot slot gen ((packet.each i gs inside).valid m)

theorem functions (ok : release bs kind.route = some p) (eqs : Raw.Full.Goal.Follows p m) :
    Functions p := by
  have read := (inspect ok).1
  cases kind with
  | gate => exact gate (WindowsContracts.decoded (Coverage.accepted (r := .gate) ok).1).2.1 read
  | files => exact files (WindowsContracts.decoded (Coverage.accepted (r := .files) ok).1).2.1 read
  | crypto => exact crypto (WindowsContracts.decoded (Coverage.accepted (r := .crypto) ok).1).2.1 read
  | tls => exact tls ok
  | echo =>
    have bundle := (HostReserve.VC.Package.Echo.inspected (checked ok).2.1).2.1
    intro i f slot body
    obtain ⟨gs,gen,_,all⟩ := (bundle.all eqs).functions i f slot body
    exact ⟨gs,gen,all⟩

#print axioms direct
#print axioms sorted
#print axioms gate
#print axioms files
#print axioms crypto
#print axioms tls
#print axioms functions
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
