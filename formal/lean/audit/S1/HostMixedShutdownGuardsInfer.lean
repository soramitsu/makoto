import HostMixedShutdownGuardsEvaluate

/-! Recover every interval between locks directly from the worker.
    The clock and source state determine the search, and every
    successful result must explain itself by an actual guarded route. -/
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
variable {w : Mutex.Start} {out : Prefix} {lock : Continuous.Lock}
    {e : Continuous.Counter} {ns : List Nat}
open Continuous.Early (longest)

def inferRoute (p : Schema.Program) (f : Func) (b : Budget) :
    Nat → Watch → Mutex.Start → Option Continuous.Counter
  | fuel,s,w => do
    match ← Continuous.locate p b w with
    | .retire => none
    | .add i =>
      let out ← walk p f b i s w.ctrl w.data.host
      guard (before p b w.ctrl out.choices)
      add p b w out
    | .lock i =>
      match fuel with
      | 0 => none
      | k+1 =>
        let out ← walk p f b i s w.ctrl w.data.host
        guard (before p b w.ctrl out.choices)
        let lock ← capture p w out
        inferRoute p f b k out.samples (Continuous.back lock 23)
termination_by k _ _ => k

theorem explain (hit : inferRoute p f b k s w = some e) :
    ∃ n ns, route p f b n ns s w = some e ∧ ns.length ≤ k := by
  induction k using Nat.strongRecOn generalizing s w with
  | ind k ih =>
    rw [inferRoute] at hit
    cases whereAt : Continuous.locate p b w with
    | none => simp [whereAt] at hit
    | some atSite =>
      cases atSite with
      | retire => simp [whereAt] at hit
      | add i =>
        refine ⟨i,[],?_,Nat.zero_le _⟩
        rw [route]
        simpa only [whereAt,Option.bind_eq_bind,Option.bind_some] using hit
      | lock i =>
        cases k with
        | zero => simp [whereAt] at hit
        | succ k =>
          simp only [whereAt,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
            Calls.guarded] at hit
          obtain ⟨out,walked,_,early,d,found,next⟩ := hit
          obtain ⟨last,rest,path,room⟩ := ih k (Nat.lt_succ_self k) next
          refine ⟨last,i::rest,?_,Nat.succ_le_succ room⟩
          rw [route]
          simp [walked,early,found,guard,path]

theorem Ready.infer (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : route p f b n ns s w = some e) (room : ns.length ≤ k) :
    inferRoute p f b k s w = some e := by
  induction ns generalizing s w k with
  | nil =>
    rw [route] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    obtain ⟨out,walked,_,early,found⟩ := hit
    have atSite := (ready.added slot walked early found).1
    rw [inferRoute]
    simp [atSite,walked,early,guard,found]
  | cons i ns ih =>
    rw [route] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    obtain ⟨out,walked,_,early,d,found,next⟩ := hit
    obtain ⟨atSite,_,_,resumed⟩ := ready.locked slot walked early found
    cases k with
    | zero => simp at room
    | succ k =>
      have rest := ih (resumed 23 (Nat.le_refl _)) next (Nat.le_of_succ_le_succ room)
      rw [inferRoute]
      simp [atSite,walked,early,guard,found,rest]

theorem Ready.exactRoute (ready : Ready p b s w) (slot : p.fns[7]? = some f) :
    inferRoute p f b (Continuous.Early.allowance b w) s w = some e ↔
    ∃ n ns, route p f b n ns s w = some e := by
  constructor
  · intro ok
    obtain ⟨last,rest,hit,_⟩ := explain ok
    exact ⟨last,rest,hit⟩
  rintro ⟨last,rest,hit⟩
  exact ready.infer slot hit (Continuous.Early.exactDepth (ready.longest slot hit)).2.1

#print axioms explain
#print axioms Ready.infer
#print axioms Ready.exactRoute
end Makoto.S1.Raw.EchoBudget.Guards
