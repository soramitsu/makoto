import FrameRawObserved
import ScalarHostVerifier
import CoreVCNativeLink

/-! Execute the checked host transport and the raw frame interpreter on
    each ordered branch. An accepted trace keeps every request, including
    repeats, and its exact measured counter. Neither answers nor fuel are
    supplied by the certificate. -/

namespace Makoto.S1.ScalarHost.Execution
open NativeProof RuntimeTrace RuntimeEntry TypeErasure RuntimeRefinement HostMatrixSource
open Frames Frames.Observed EvidenceReplay CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

abbrev Request := EvidenceReplay.Matrix × Weights

def Seen (host : Calls) (qs : List Request) : Prop :=
  ∀ q ∈ qs, Host host q.1 q.2 (.ok true)

def execute (p : Program) (f : TypedFn) (q : Request) : Option Observation :=
  match build q.1 q.2 with
  | .invoke c w n => do
    let (ticks,yes) ← Frames.Raw.verdict p Cursor.budget (Storage.start f (params c w n))
    guard yes
    return ⟨c,w,n,ticks,true⟩
  | _ => none

def Exact (p : Program) (f : TypedFn) (q : Request) (r : Observation) : Prop :=
  build q.1 q.2 = .invoke r.cells r.weights r.columns ∧
  Frames.Raw.verdict p Cursor.budget (Storage.start f (params r.cells r.weights r.columns)) =
    some (r.ticks,r.answer) ∧ r.answer = true

variable {p : Program} {f : TypedFn} {q : Request} {r : Observation}
    {qs : List Request} {rs : List Observation} {host : Calls}

theorem dispatched : execute p f q = some r ↔ Exact p f q r := by
  constructor
  · intro result
    cases sent : build q.1 q.2 with
    | reject | limit => simp [execute,sent] at result
    | invoke c w n =>
      simp only [execute,sent,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at result
      obtain ⟨⟨ticks,answer⟩,hit,_,yes,rfl⟩ := result
      have : answer = true := by simpa [guard] using yes
      subst answer
      exact ⟨sent,hit,rfl⟩
  · rintro ⟨sent,hit,yes⟩
    cases r
    simp_all [execute,guard]

theorem ordered : qs.mapM (execute p f) = some rs ↔ Each (Exact p f) qs rs := by
  induction qs generalizing rs with
  | nil =>
    constructor
    · intro done
      cases Option.some.inj done
      exact .nil
    · rintro ⟨⟩
      rfl
  | cons q qs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨r,done,rs,rest,rfl⟩
      exact .cons (dispatched.mp done) (ih.mp rest)
    · intro log
      cases log with
      | cons first rest => exact ⟨_,dispatched.mpr first,_,ih.mpr rest,rfl⟩

theorem checked (log : Each (Exact p f) qs rs) : Frames.Raw.covered p f (calls rs) := by
  apply histories
  induction log with
  | nil => simp
  | cons first _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,first.2.1⟩
    exact ih _ tail

theorem observed (log : Each (Exact p f) qs rs) : Seen (calls rs) qs := by
  have rows : ∀ q ∈ qs, ∃ r ∈ rs, Exact p f q r := by
    induction log with
    | nil => simp
    | cons first _ ih =>
      intro q mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_,List.mem_cons_self,first⟩
      obtain ⟨r,found,yes⟩ := ih _ tail
      exact ⟨r,List.mem_cons_of_mem _ found,yes⟩
  intro q mem
  obtain ⟨r,found,sent,_,yes⟩ := rows q mem
  rw [← yes]
  exact reported found sent

/-- Recover an accepted trace on just the requested calls. We do not
    require agreement on unrelated accepted invocations. -/
def Agrees (p : Program) (f : TypedFn) (host : Calls) (qs : List Request) : Prop :=
  ∀ q ∈ qs, ∀ c w n, build q.1 q.2 = .invoke c w n →
    host c w n (.ok (.returned (.bool true))) →
    ∃ ticks, Frames.Raw.verdict p Cursor.budget (Storage.start f (params c w n)) = some (ticks,true)

theorem localize (all : Frames.Raw.agreesAtBudget p f host) : Agrees p f host qs :=
  fun _ _ c w n made yes => all c w n ⟨_,_,made⟩ yes

theorem replay (seen : Seen host qs) (agree : Agrees p f host qs) :
    ∃ rs, qs.mapM (execute p f) = some rs := by
  induction qs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨rs,rest⟩ := ih (fun r mem => seen r (List.mem_cons_of_mem _ mem))
      (fun r mem => agree r (List.mem_cons_of_mem _ mem))
    have yes := seen q List.mem_cons_self
    cases sent : build q.1 q.2 with
    | reject | limit => simp [Host,sent] at yes
    | invoke c w n =>
      simp only [Host,sent] at yes
      obtain ⟨out,called,result⟩ := yes
      cases (accepting out).mp result.symm
      obtain ⟨ticks,done⟩ := agree q List.mem_cons_self _ _ _ sent called
      exact ⟨⟨c,w,n,ticks,true⟩::rs,ordered.mpr (.cons ⟨sent,done,rfl⟩ (ordered.mp rest))⟩

run_cmd do
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``replay

end Makoto.S1.ScalarHost.Execution
