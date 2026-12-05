import audit.NativeProof.BinderTranslation
import audit.NativeProof.RadixBinderSource

namespace NativeProof.RadixBinders

/-- Each row represents one declaration parameter. Ukehi's independently
regenerated expressions can have different internal binder IDs. Its printer
chooses a lexical spelling, whereas the radix matcher creates a fresh ID. -/
structure Param (N : Type) where
  stored : Nat
  fresh : Nat
  printed : N

def seek [DecidableEq K] (key : K) : List (K × A) → Option A
  | [] => none
  | (i,v)::tail => if i=key then some v else seek key tail

private theorem paired (ps : List P) (f : P → K) (g : P → A) :
    (ps.map f).zip (ps.map g) = ps.map (fun x => (f x,g x)) := by
  induction ps with
  | nil => rfl
  | cons h t ih => simp [ih]

private theorem select [DecidableEq K] (ps : List P) (f : P → K) (g : P → A) (p : P)
    (unique : (ps.map f).Nodup) (member : p ∈ ps) :
    seek (f p) (ps.map fun x => (f x,g x)) = some (g p) := by
  induction ps with
  | nil => cases member
  | cons h t ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | there
    · simp [seek]
    · have diff : f h ≠ f p := fun eq => fresh (eq ▸ List.mem_map_of_mem there)
      simpa [seek,diff] using ih distinct there

/-- The table stores the original formals in declaration order. Substitution
maps them to the fresh terms produced by the classifier, in argument order. -/
def applied (ps : List (Param N)) :=
  ((formalOrder (storedOrder ps)).map Param.stored).zip ((appliedOrder (classifierOrder ps)).map Param.fresh)

def printed (ps : List (Param N)) (ρ : Nat → V) :=
  ((printerOrder ps).map Param.printed).zip (ps.map fun p => ρ p.fresh)

theorem positional [DecidableEq N] (ps : List (Param N)) (p : Param N) (ρ : Nat → V)
    (noStored : (ps.map Param.stored).Nodup) (noPrinted : (ps.map Param.printed).Nodup)
    (mem : p ∈ ps) :
    seek p.stored (applied ps) = some p.fresh ∧
    seek p.printed (printed ps ρ) = some (ρ p.fresh) := by
  simpa [applied,printed,formalOrder,storedOrder,appliedOrder,classifierOrder,printerOrder,paired] using
    And.intro (select ps Param.stored Param.fresh p noStored mem)
      (select ps Param.printed (fun q => ρ q.fresh) p noPrinted mem)

def scope (ps : List (Param N)) : BinderScope.Scope N := (ps.map fun p => (p.stored,p.printed)).reverse

private theorem member (s : BinderScope.Scope N) (i : Nat) (n : N) (h : BinderScope.byId s i=some n) :
    (i,n) ∈ s := by
  induction s with
  | nil => cases h
  | cons b s ih =>
    obtain ⟨j,v⟩ := b
    by_cases eq : j=i
    · simp [BinderScope.byId,eq] at h
      simp [eq,h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [BinderScope.byId,eq] using h))

/-- For any represented expression (including arbitrarily nested binding
operators), supplying values by the actual source order agrees with evaluation
of the emitted expression under the names opened by the real printer. The
rendered trace identifies the shared typed tree up to binder identity. -/
theorem binding [DecidableEq N] (ps : List (Param N)) (source : BinderScope.Expr Nat V)
    (output : BinderScope.Expr N V) (rendered : BinderScope.Rendered (scope ps) source output)
    (noStored : (ps.map Param.stored).Nodup) (noPrinted : (ps.map Param.printed).Nodup)
    (values : Nat → V) (missing : V) :
    source.meaning (fun i => ((seek i (applied ps)).map values).getD missing) =
    output.meaning (fun n => (seek n (printed ps values)).getD missing) := by
  apply BinderScope.rendered_meaning rendered
  intro i n found
  have inside := member _ _ _ found
  simp only [scope,List.mem_reverse,List.mem_map] at inside
  obtain ⟨p,mem,id⟩ := inside
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
  obtain ⟨a,b⟩ := positional ps p values noStored noPrinted mem
  simp [a,b]

end NativeProof.RadixBinders
