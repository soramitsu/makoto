import OpenCoreNested
import OpenCoreDirect

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open Entry (Event Answered)
open FullTrace (Eval)

variable {p : Schema.Program} {c d : Config} {ls ks : List Label}
  {u : State} {i : Nat} {xs : List Int} {n : Nat}

theorem forget (h : Steps p c ls d) : Prefix p c ls.length d := by
  induction h with
  | nil => exact .nil
  | cons first _ rest => exact prepend first rest

theorem recover (h : Prefix p c n d) : ∃ ls, Steps p c ls d ∧ ls.length = n := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | snoc _ edge ih =>
    obtain ⟨ls,path,len⟩ := ih
    exact ⟨_,chain path (.cons edge .nil),by simp [len]⟩

theorem splitTrace (h : Steps p c ks d) (full : Steps p c ls ⟨[],u⟩) :
    ∃ rest, ls = ks ++ rest ∧ Steps p d rest ⟨[],u⟩ := by
  induction h generalizing ls with
  | nil => exact ⟨ls,rfl,full⟩
  | cons edge _ ih =>
    cases full with
    | nil => contradiction
    | cons actual later =>
      cases Option.some.inj (actual.symm.trans edge)
      obtain ⟨rest,eq,tail⟩ := ih later
      exact ⟨rest,by simp [eq],tail⟩

theorem uniqueTrace (h : Steps p c ks d) (empty : d.stack = [])
    (full : Steps p c ls ⟨[],u⟩) : ks = ls ∧ d = ⟨[],u⟩ := by
  obtain ⟨rest,eq,tail⟩ := splitTrace h full
  cases tail with
  | nil => exact ⟨by simp [eq],rfl⟩
  | cons edge _ => exact absurd (enabled edge) (by simp [empty])

/-- The terminal machine trace, the big-step derivation (including
the preorder event list), every prefix and every S1 terminating run
refer to the same execution. -/
def History (p : Schema.Program) (i : Nat) (xs : List Int) (c : Config) :=
  ∃ f code u es ls,
    c = start f code xs ∧
    (∀ t ys, Eval p (.block f code (initial xs)) t ys ↔ t = u ∧ ys = es) ∧
    (∀ e ∈ es, Answered p e) ∧ Balanced ls es ∧ Steps p c ls ⟨[],u⟩ ∧
    (∀ d ks, Steps p c ks d → ∃ rest, ls = ks ++ rest ∧ Steps p d rest ⟨[],u⟩) ∧
    (∀ d ks, d.stack = [] → (Steps p c ks d ↔ ks = ls ∧ d = ⟨[],u⟩)) ∧
    (∀ d v, (∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) c d (.ret v) g) ↔
      d = ⟨[],u⟩ ∧ v = result p i ⟨[],u⟩)

theorem connect {f : Schema.Func} {code : List Schema.Stmt} {es : List Event}
    (valid : ∀ e ∈ es, Answered p e)
    (ev : ∀ t ys, Eval p (.block f code (initial xs)) t ys ↔ t = u ∧ ys = es)
    (i : Nat) : History p i xs (start f code xs) := by
  obtain ⟨ls,h,b⟩ := nested ((ev u es).mpr ⟨rfl,rfl⟩) []
  refine ⟨f,code,u,es,ls,rfl,ev,valid,b,h,fun _ _ path => splitTrace path h,?_,?_⟩
  · intro d ks empty
    exact ⟨fun path => uniqueTrace path empty h,fun ⟨eq,pos⟩ => eq.symm ▸ pos.symm ▸ h⟩
  · intro d v
    rw [observe]
    constructor
    · rintro ⟨⟨_,path⟩,empty,rfl⟩
      obtain ⟨_,seen,_⟩ := recover path
      obtain ⟨_,rfl⟩ := uniqueTrace seen (List.isEmpty_iff.mp empty) h
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨_,forget h⟩,rfl,rfl⟩

theorem history (coverage : Coverage p) (pre : Begins p i xs c) : History p i xs c := by
  cases pre with
  | main empty main pos code _ =>
    obtain ⟨_,j,g,stmts,t,events,entry,atIndex,source,_,_,valid,run⟩ := coverage
    cases Option.some.inj (main.symm.trans entry)
    cases Option.some.inj (pos.symm.trans atIndex)
    cases Option.some.inj (code.symm.trans source)
    subst xs
    exact connect valid run _
  | procedure lower other pos read adm =>
    obtain ⟨_,_,_,_,valid,run⟩ := privateRun coverage.1 lower other pos read adm
    exact connect valid run _

#print axioms forget
#print axioms recover
#print axioms splitTrace
#print axioms uniqueTrace
#print axioms connect
#print axioms history
end Makoto.S1.CoreVC.Native.OpenCore
