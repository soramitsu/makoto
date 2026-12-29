import HostMixedReceiptChoices

/-! Reading the suffix after a guarded replacement of the prefix.
    The same guard must establish both the write and its exact length.
    The opposite branch must establish that the source is unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Agreement

def sized (guard w : Term) (hi : Int) : Term :=
  .bin .imp guard (.bin .eq (.len w) (.bin .sub (.int hi) (.int 0)))

def unchanged (guard dst src : Term) : Term → Bool
  | .bin .imp (.not a) b =>
    decide (guard = a ∧ Term.bin .eq dst src ∈ Intervals.pieces b)
  | _ => false

def matched (hs : List Term) (dst src : Term) (i : Int) : Term → Bool
  | .bin .imp guard (.bin .eq a (.splice b (.int lo) (.int hi) w)) =>
    decide (a = dst ∧ b = src ∧ lo = 0 ∧ hi ≤ i ∧ sized guard w hi ∈ hs) &&
      hs.any (unchanged guard dst src)
  | _ => false

def readBack (hs : List Term) : Term → Bool
  | .bin .eq (.get u x (.int i)) (.get v y (.int j)) =>
    decide (u = v ∧ i = j) && hs.any (matched hs (Limits.lookupValue x hs) y i)
  | _ => false

def inspect (g : Obligation) : Bool :=
  let hs := (Intervals.split g).hyps
  match g.claim with
  | .bin .imp _ b => readBack hs b
  | t => readBack hs t

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {s : List Term} {t guard dst src w : Term} {hi i : Int}

theorem untouched (ty : Schema.Ty) (after : hi ≤ i)
    (size : (Term.bin .eq (.len w) (.bin .sub (.int hi) (.int 0))).holds p ρ) :
    (Term.get ty (.splice src (.int 0) (.int hi) w) (.int i)).val p ρ =
      (Term.get ty src (.int i)).val p ρ := by
  have count := congrArg Image.num (Term.holdsEq.mp size)
  simp [numeric] at count
  have offset : (w.val p ρ).children.length ≤ i.toNat := by omega
  have align : hi.toNat + (i.toNat - (w.val p ρ).children.length) = i.toNat := by omega
  simp [nth,List.getElem?_append_right offset,List.getElem?_drop,align]

theorem unmodified (yes : t.holds p ρ) (ok : unchanged guard dst src t = true)
    (no : ¬ guard.holds p ρ) : dst.val p ρ = src.val p ρ := by
  unfold unchanged at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,mem⟩ := of_decide_eq_true ok
  exact Intervals.implied (yes no) _ mem

theorem matching (known : TrueAt p ρ s) (yes : t.holds p ρ)
    (ok : matched s dst src i t = true) (ty : Schema.Ty) :
    (Term.get ty dst (.int i)).val p ρ = (Term.get ty src (.int i)).val p ρ := by
  unfold matched at ok
  split at ok <;> try contradiction
  rename_i a left right lo hi written
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨⟨rfl,rfl,rfl,after,length⟩,h,mem,opp⟩ := ok
  by_cases pass : a.holds p ρ
  · have value := yes pass
    have count := known _ length
    exact (congrArg (fun d : Image => nth (Raw.Full.Goal.default p ty) d.children i) value).trans
      (untouched ty after (count pass))
  simp only [Term.valGet,unmodified (known _ mem) opp pass]

theorem recovered (known : TrueAt p ρ s) (ok : readBack s t = true) : t.holds p ρ := by
  unfold readBack at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨⟨rfl,rfl⟩,h,mem,hit⟩ := ok
  rename_i ty _ _ _
  simpa only [Term.holdsEq,Term.valGet,Limits.found known] using
    matching known (known _ mem) hit ty

theorem inspected {g : Obligation} (yes : inspect g = true) : g.Valid p := by
  apply Intervals.combined
  intro _ _ known
  unfold inspect at yes
  dsimp only at yes
  change g.claim.holds _ _
  split at yes
  · rename_i eq
    rw [eq,Term.holdsImp]
    exact fun _ => recovered known yes
  exact recovered known yes

end Receipts.Agreement

#print axioms Receipts.Agreement.untouched
#print axioms Receipts.Agreement.unmodified
#print axioms Receipts.Agreement.matching
#print axioms Receipts.Agreement.recovered
#print axioms Receipts.Agreement.inspected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
