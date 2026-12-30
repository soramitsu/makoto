import HostMixedShutdownGuardsEffect

/-! Replay real worker instructions from a granted activation.
    The only loop test is on the observed slots. In particular
    there is no spent test or assumed tick bound in the replay. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}

structure Prefix where
  state : Config Window
  data : Mem
  samples : Watch
  choices : List Advice

def walk (p : Schema.Program) (f : Func) (b : Budget) :
    Nat → Watch → Config Window → Mem → Option Prefix
  | 0,s,c,m =>
    if Continuous.aligned b c m && Continuous.eng.shape p f m then some ⟨c,m,s,[]⟩ else none
  | n+1,s,c,m => do
    guard (Continuous.aligned b c m && Continuous.eng.shape p f m)
    let .ok ⟨u,a,none⟩ := effectAt machine Continuous.eng p f m c.live.stack | none
    let r ← s.check p (erase machine c) m.calls.live.store a
    let e := step machine p b a c
    let .running := e.status | none
    let out ← walk p f b n r e.state u
    return {out with choices := a::out.choices}

structure Checked (p : Schema.Program) (f : Func) (b : Budget) (t : Tokens)
    (c : Config Window) (m : Mem) (n : Nat) (out : Prefix) : Prop where
  counts : Counts p b t (erase machine c) out.choices
  controls : run machine p b c out.choices = (.running,out.state)
  length : out.choices.length = n
  budget : Paid p b t (erase machine c) →
    Continuous.run p f b n c m = some (out.state,out.data) ∧
      ∃ next, Bound out.samples next ∧ Paid p b next (erase machine out.state)

variable {out : Prefix}

theorem checkedPath (bound : Bound s t) (hit : walk p f b n s c m = some out) :
    Checked p f b t c m n out := by
  induction n generalizing t s c m out with
  | zero =>
    rw [walk] at hit
    split at hit <;> try contradiction
    rename_i aligned
    cases hit
    refine ⟨trivial,rfl,rfl,fun paid => ⟨?_,_,bound,paid⟩⟩
    rw [Continuous.run,if_pos aligned]
  | succ n ih =>
    rw [walk] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,shape,hit⟩ := hit
    split at hit <;> try contradiction
    rename_i u a ran
    simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨r,sample,hit⟩ := hit
    split at hit <;> try contradiction
    rename_i status
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨tail,after,rfl⟩ := hit
    obtain ⟨allowed,next⟩ := sampled bound ran sample
    have rest := ih next after
    refine ⟨⟨allowed,fun _ => ?_⟩,?_,?_,?_⟩
    · rw [← simulation machine]
      exact rest.counts
    · simp only [run,status,continuing,if_true]
      exact rest.controls
    · simp [rest.length]
    intro paid
    have funded := (advance paid allowed).2 (by simp [status,continuing])
    obtain ⟨go,final⟩ := rest.budget funded
    refine ⟨?_,final⟩
    have ok : Continuous.aligned b c m && Continuous.eng.shape p f m := by
      simpa [guard] using shape
    simp only [Continuous.run,ok,notSpent paid,Bool.not_false,Bool.and_self,guard,
      ite_true,Option.bind_eq_bind,pure,Option.bind_some,ran,status,go]

#print axioms checkedPath
end Makoto.S1.Raw.EchoBudget.Guards
