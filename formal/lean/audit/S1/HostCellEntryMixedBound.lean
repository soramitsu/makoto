import HostCellEntryTransfer

/-! An ordinary return and a constructor handoff are alternatives of
    one generated entry rule. Every allocation stream and every host
    tape is quantified before choosing which alternative occurred. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
open Schema Raw.Full Raw.Full.Goal
open Tasks.Selection.Terminal.Search
open Mutex.Accept.Joined (Path prepend)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {n k j : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {rest : Driver obs} {test : Raw.Full.Value → Bool} {x y : Phase obs}
    {out : PoolState obs}

open HostReserve.VC (actual snapshot attach boot)
variable {input : HostReserve.VC.Input} {answers : Responses obs}
    {o : Heap.Oracle} {rs : Machine.Tape obs}

variable [Meaning]

structure Obligations (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func)
    (rest : Driver obs) (answers : Responses obs) (test : Raw.Full.Value → Bool) (n : Nat) :
    Prop where
  requires : Static.Admissible p f input.args ∧ Requires p f input.args
  start : ∃ c t, Dispatch.Rules.Initial p input f c t ∧
    Dispatch.Rules.generate p f obs input.budget false (Dispatch.Rules.post p input f)
      (resumeCheck p input rest answers test n) input.fuel c (boot input f t)
  coverage : ∀ o, Exact (machine p input.budget o rest) answers
  result : ∀ v, test v = true → ∀ store, Promises p f input.args store v

def Satisfies (p : Schema.Program) (a : HostBox.Request obs) (f : Func) (rest : Driver obs)
    (n : Nat) : Dispatch.Result obs → Prop
  | .ordinary (.rejected ..) => False
  | .ordinary (.success answer) => Dispatch.Rules.Restored p f a answer ∧
      Promises p f a.args answer.memory.host.calls.live.store answer.value
  | .handoff q => ∃ c t k, Opening p a q f c t ∧ 0 < k ∧ k ≤ a.fuel ∧
      measured p f a a.fuel c (HostBox.start a f t) = some (k,q) ∧
      Correct p a rest (k+n)

theorem allInputs (dec : Raw.decodeAll bs = some p)
    (ok : Obligations p input f rest answers test n) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∀ o, ∀ tape : Machine.Tape obs,
      let req := actual input o tape
      Satisfies p req f rest n (Dispatch.read bs req) := by
  obtain ⟨c,t,init,gen⟩ := ok.start
  refine ⟨Raw.uniqueAt dec,?_⟩
  intro oracle tape
  have accepted := (Dispatch.Rules.entry init dec).mp gen oracle tape
  dsimp only
  cases eq : Dispatch.read bs (actual input oracle tape) with
  | ordinary answer =>
    rw [eq] at accepted
    cases answer with
    | rejected => exact Bool.false_ne_true accepted.2
    | success => exact ⟨Dispatch.Rules.restored init dec eq,accepted⟩
  | handoff r =>
    rw [eq] at accepted
    simp only [Dispatch.read,EchoLock.decodeExact,dec] at eq
    obtain ⟨g,z,u,h⟩ := Dispatch.handoff.mp eq
    cases Option.some.inj (h.function.symm.trans init.slot)
    have scheduled := resumed h (ok.coverage oracle) accepted
    obtain ⟨m,pos,le,paid,done⟩ := combined h scheduled
    exact ⟨z,u,m,h,pos,le,paid,_,z,u,r,h,ok.requires.1,ok.requires.2,h.owners,h.issued.2.1,
      fun _ _ path => paths done ok.result path⟩

#print axioms allInputs
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
