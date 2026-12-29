import HostTaskCallbackFrames
import HostTaskEchoDriver

/-! Follow a fetched lock instruction to its target. Every reachable
    declaration from a fresh callback entry remains total and uses at most
    allocation. The bound says nothing about a proof of termination. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Callback
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Raw
variable {s : Raw.Config Window} {a : Advice} {tape : List Advice}
variable {w next : Window} {k : Spine Window} {st : Stmt}

theorem resource (ok : inspect p = true) (slot : p.fns[i]? = some f)
    (present : edge ∈ edges f) (spawn : edge.kind = .spawn) :
    Schema.Effect.Thread ∈ f.effects ∧ Schema.Effect.Alloc ∈ f.effects := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ (List.mem_of_getElem? slot)
  have permit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 edge present
  simp only [permits,Option.any_eq_true] at permit
  obtain ⟨_,_,allowed⟩ := permit
  simpa [threads,spawn] using (Bool.and_eq_true_iff.mp allowed).1

theorem needs {op : Intrinsic} {e : Schema.Effect} (ok : inspect p = true)
    (slot : p.fns[i]? = some f) (quiet : Restricted f)
    (primitive : f.intrinsic = some op) (cost : intrinsic op = some e) :
    e = Schema.Effect.Alloc := by
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 f (List.mem_of_getElem? slot)
  exact quiet.2 e (by simpa [own,primitive,cost] using (Bool.and_eq_true_iff.mp checks).1)

def Permitted (p : Schema.Program) (d : Link) : Prop :=
  d.kind = .call ∧ ∃ g, p.fns[d.target]? = some g ∧ Restricted g ∧
    ∀ op e, g.intrinsic = some op → intrinsic op = some e → e = Schema.Effect.Alloc

theorem fetched (ok : inspect p = true) (valid : Protected p s)
    (stack : s.live.stack = .block w :: k) (read : Raw.machine.fetch w = some (st,next))
    (hit : edge ∈ atSite st.site st.kind) : Permitted p edge := by
  obtain ⟨f,slot,present⟩ := valid.1.link stack read hit
  obtain ⟨_,found,quiet⟩ := valid.2.1
  cases Option.some.inj (slot.symm.trans found)
  obtain ⟨plain,g,target,good⟩ := inheritCall ok slot quiet present
  exact ⟨plain,g,target,good,fun _ _ => needs ok target good⟩

def read (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard (inspect p)
  return p

theorem checked (ok : read bs = some p) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧ inspect p = true := by
  simp only [read,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,dec,_,guarded,rfl⟩ := ok
  exact ⟨Raw.uniqueAt dec,guarded⟩

theorem fromBytes {z : Raw.Config Window} (ok : read bs = some p)
    (src : Sourced p s) (stack : s.live.stack = .block w :: k)
    (readAt : Raw.machine.fetch w = some (st,next))
    (present : edge ∈ atSite st.site st.kind) (locked : edge.kind = .lock)
    (init : Raw.beginAt Raw.machine p edge.target = some z) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    let u := (Raw.run Raw.machine p b z tape).2
    Protected p u ∧
      ∀ w k st next, u.live.stack = .block w :: k → Raw.machine.fetch w = some (st,next) →
        ∀ d ∈ atSite st.site st.kind, Permitted p d := by
  obtain ⟨unique,policy⟩ := checked ok
  obtain ⟨f,slot,hit⟩ := src.link stack readAt present
  obtain ⟨g,target,_,quiet⟩ := body policy slot hit locked
  have held := execution (b := b) (tape := tape) policy init ⟨g,target,quiet⟩
  exact ⟨unique,held,fun _ _ _ _ top fetch _ => fetched policy held top fetch⟩

#print axioms resource
#print axioms needs
#print axioms fetched
#print axioms checked
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Callback
