import HostMixedShutdownBudgetStep
import HostMixedShutdownBudgetChecked

/-! A bounded loop trace from the decoded worker entry cannot
    exhaust either interpreter budget. Preserve credit at every
    resumable prefix for the separate scheduler lock check. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

variable {t : Tokens} {cs : List Advice}

theorem runPaid (paid : Paid p b t c) (counts : Counts p b t c cs) :
    let out := run source p b c cs
    Clear out.1 ∧ (continuing out.1 = true → ∃ u, Paid p b u out.2) := by
  induction cs generalizing t c with
  | nil =>
    exact ⟨⟨by simp [run],by simp [run]⟩,fun _ => ⟨_,paid⟩⟩
  | cons a cs ih =>
    obtain ⟨safe,next⟩ := paidStep paid counts.1
    simp only [run]
    split
    · rename_i yes
      exact ih (next yes) (counts.2 yes)
    rename_i no
    exact ⟨safe,fun h => False.elim (no h)⟩

theorem lock (paid : Paid p b t c)
    (atSite : c.live.stack = .block (stmt::tail)::xs)
    (found : plan p {} stmt = .call i true false code) :
    c.ticks + 27 ≤ b.steps ∧ c.saved.length + 3 ≤ b.depth := by
  obtain ⟨d,n,m,active,_,enough,room⟩ := paid
  rw [atSite] at active
  cases active with
  | block part _ =>
    cases part with
    | cons head _ =>
      have fit := head {}
      rw [found] at fit
      cases fit with
      | @call _ _ n _ _ _ _ _ depth =>
        have extra : 26 ≤ callCost true n := lockRoom
        have deep := depth rfl
        omega

def quoteWorker (p : Program) : Option Nat := do
  let f ← p.fns[14]?
  scan p 256 14 3 (← f.body)

def worker : Budget := ⟨700000000000000,4⟩

def checked (p : Program) : Bool :=
  (quoteWorker p).any (fun n => decide (n ≤ worker.steps))

theorem initialPaid (ok : checked p = true) :
    ∃ c, beginAt source p 14 = some c ∧ Paid p worker {} c := by
  simp only [checked,quoteWorker,Option.bind_eq_bind,Option.any_eq_true,
    Option.bind_eq_some_iff,decide_eq_true_eq] at ok
  obtain ⟨n,⟨f,slot,body,code,scannedCode⟩,le⟩ := ok
  refine ⟨⟨start source 14 body,[],0⟩,by simp [beginAt,slot,code],?_⟩
  have result := scanned p 256 _ _ _ _ scannedCode
  exact ⟨3,n+0,0,.block result .empty,.empty,by simpa using le,by show 0 + 3 < 4; decide⟩

theorem entry {w : Config Window} (ok : checked p = true)
    (start : beginAt machine p 14 = some w) : Paid p worker {} (erase machine w) := by
  obtain ⟨_,found,paid⟩ := initialPaid ok
  rw [← initial machine,start,Option.map_some] at found
  cases found
  exact paid

theorem adequate {w : Config Window} (ok : checked p = true)
    (start : beginAt machine p 14 = some w)
    (counts : Counts p worker {} (erase machine w) cs) :
    let out := run machine p worker w cs
    Clear out.1 ∧ (continuing out.1 = true → ∃ u, Paid p worker u (erase machine out.2)) := by
  have res := runPaid (entry ok start) counts
  rw [← projects machine] at res
  exact res

#print axioms runPaid
#print axioms lock
#print axioms initialPaid
#print axioms entry
#print axioms adequate
end Makoto.S1.Raw.EchoBudget
