import SpillMemory

/-!
A loop cut may discard dead registers and stack slots. It cannot
introduce a new value for a live slot. The argument uses the actual
checks in head, including the two data pointers and all twelve saves.
-/
namespace NiuePay.A64.Deferred.Spill
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 420000

def resumeCPU : Stop → CPU
  | .fast i d o neg => atHead true o d i neg
  | .slow i d => atHead false (reserve d) d i 0
  | .done out => abi out.totals

variable {n : Lengths} {e : Env} {s : CPU} {m : Bytes.Memory} {b : Bool}
  {stop : Stop} {k : Nat} {w : Word}

private def saved : Value → Nat → Bool
  | .saved j, r => j == r
  | _, _ => false

private def data : Value → Nat → Bool
  | .data j, c => j == c
  | _, _ => false

private theorem passed {p : Bool} {u : Unit} (h : guard (p = true) = (some u : Option Unit)) :
    p = true := by
  cases p <;> simp_all [guard]

private def keep (off : Nat) : Value :=
  match saves.lookup off with
  | some r => .saved r
  | none => .unknown

private theorem retained (checked : (saves.all fun (i,r) => saved (s.stack i) r) = true)
    (live : word e n (keep k) = some w) : word e n (s.stack k) = some w := by
  unfold keep at live
  cases lookup : saves.lookup k with
  | none => rw [lookup] at live; contradiction
  | some r =>
    rw [lookup] at live
    obtain ⟨xs, ys, parts, _⟩ := List.lookup_eq_some_iff.mp lookup
    have mem : (k, r) ∈ saves := by rw [parts]; simp
    have tag : saved (s.stack k) r = true := List.all_eq_true.mp checked (k,r) mem
    cases val : s.stack k <;> simp [val, saved] at tag
    rw [tag]
    exact live

private theorem dataTag {v : Value} {j : Nat} (h : data v j = true) : v = .data j := by
  cases v <;> simp [data] at h
  rw [h]

private theorem liveSlots {d : Totals} {o : Opening} {i neg : Word}
    (checked : (saves.all fun (a,r) => saved (s.stack a) r) = true)
    (pointers : (data (s.stack 16) 6 && data (s.stack 24) 5) = true)
    (at0 : b = true → scalar n (s.stack 0) = some d.sl)
    (at8 : b = true → scalar n (s.stack 8) = some o.ch)
    (at32 : scalar n (s.stack 32) = some (if b then o.cl else d.cl))
    (at40 : scalar n (s.stack 40) = some (if b then o.wl else d.wl))
    (live : word e n ((atHead b o d i neg).stack k) = some w) :
    word e n (s.stack k) = some w := by
  obtain ⟨p, q⟩ := Bool.and_eq_true _ _ |>.mp pointers
  simp only [atHead] at live
  split at live
  · split at live
    · rename_i h
      rw [scalarWord e (at0 h)]
      exact live
    · contradiction
  · split at live
    · rename_i h
      rw [scalarWord e (at8 h)]
      exact live
    · contradiction
  · rw [dataTag p]; exact live
  · rw [dataTag q]; exact live
  · rw [scalarWord e at32]; exact live
  · rw [scalarWord e at40]; exact live
  · exact retained checked live

theorem atCut (h : head n s b = some stop) (held : Holds e n m s) :
    Holds e n m (resumeCPU stop) := by
  intro k aligned limit w live
  apply held k aligned limit w
  simp only [head, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨u, keep, _, _, v, ptrs, h⟩ := h
  change guard ((saves.all fun (a,r) => saved (s.stack a) r) = true) = some u at keep
  change guard ((data (s.stack 16) 6 && data (s.stack 24) 5) = true) = some v at ptrs
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  all_goals
    repeat' obtain ⟨_, _, h⟩ := h
    unfold resumeCPU at live
    refine liveSlots (passed keep) (passed ptrs) ?_ ?_ ?_ ?_ live
    all_goals first | assumption | (intro; contradiction) | (intro; assumption)

#print axioms atCut
end NiuePay.A64.Deferred.Spill
