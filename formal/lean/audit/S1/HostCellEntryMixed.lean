import HostCellEntryCompatibility

/-! One entry rule for paths returning ordinarily and paths creating a
    scheduler. Only reached constructor sites need a frame predicate.
    The local proof need not predict whether control will switch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

namespace Rules

open HostReserve.VC (snapshot attach fill strip operation nextAt agree select)

variable {st : State} {rs tail : Machine.Tape obs} {act : X Change}
  {Q : Goal} {J : Continue} {allow : Bool}

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable [Meaning]

def post (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func) : Goal :=
  fun _ st value => Promises p f input.args st.calls.live.store value

def hands (inv : Contract obs) (fid : Nat) : Continue :=
  fun c st => ∀ rs : Machine.Tape obs, inv.frame fid ⟨c,attach st rs,fun _ => none⟩

structure Goals (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func)
    (allow : Bool) (inv : Contract obs) (rest : Driver obs) (tags : WorkerTags) : Prop where
  requires : Static.Admissible p f input.args ∧ Requires p f input.args
  booted : ∃ c t, Initial p input f c t ∧
    generate p f obs input.budget allow (post p input f) (hands inv input.fid)
      input.fuel c (boot input f t)
  exit : ∀ value, inv.result input.fid value → ∀ t, Promises p f input.args t value
  localSteps : Constructor.AllGoals inv p input.budget rest
  rights : Others inv p input.budget rest tags

def Safe (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (allow : Bool) (inv : Contract obs) (rest : Driver obs) (tags : WorkerTags) :
    Result obs → Prop
  | .ordinary (.rejected why ..) => why = .limit ∧ allow = true
  | .ordinary (.success answer) => Restored p f a answer ∧
      Promises p f a.args answer.memory.host.calls.live.store answer.value
  | .handoff q => ∃ c t, Opening p a q f c t ∧ Inventory a f t q.data ∧
      0 < q.data.stock.length ∧ Scheduled p a inv rest tags f q ∧
      ∀ phase, Reach p f a rest (origin a f c t) phase → Entry.Post p f a rest phase

theorem mixed (dec : Raw.decodeAll bs = some p)
    (checked : Goals p input f allow inv rest tags) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ o, ∀ rs : Machine.Tape obs,
      let req := actual input o rs
      Safe p req f allow inv rest tags (read bs req) := by
  obtain ⟨c,t,init,gen⟩ := checked.booted
  refine ⟨Raw.uniqueAt dec,?_⟩
  intro o rs
  have accepted := (entry init dec).mp gen o rs
  dsimp only
  cases eq : read bs (actual input o rs) with
  | ordinary result =>
    rw [eq] at accepted
    cases result with
    | rejected => exact accepted
    | success answer => exact ⟨restored init dec eq,accepted⟩
  | handoff q =>
    rw [eq] at accepted
    simp only [read,EchoLock.decodeExact,dec] at eq
    obtain ⟨g,z,y,h⟩ := handoff.mp eq
    cases Option.some.inj (h.function.symm.trans init.slot)
    have frame : inv.frame input.fid q := by
      have use := accepted q.data.host.tape
      have same : (⟨q.ctrl,attach (snapshot q.data) q.data.host.tape,fun _ => none⟩ : Node obs) = q := by
        rw [← funext h.arrived.1.blank]
        rfl
      rw [same] at use
      exact use
    have duties : Entry.AllGoals p (actual input o rs) inv rest tags :=
      ⟨⟨_,init.slot,checked.requires.1,checked.requires.2,checked.exit⟩,
        ⟨_,open_iff.mpr (handoff.mp eq),frame⟩,checked.localSteps,checked.rights⟩
    obtain ⟨_,_,_,room,schedule⟩ := (Entry.correct dec duties).2.every _ _ _ _ h
    exact ⟨z,y,h,h.owners,room,schedule,fun _ => h.progress schedule⟩

#print axioms mixed

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
