import CoreVCNativeAuto

/-! Same result contract for every admitted scalar body. Interpret the
observed instructions to define a successful result, without reading
the generator budgets, proof plans, symbolic paths or evidence. -/
namespace Makoto.S1.CoreVC.Native.Auto
open Bridge NativeProof Windows Verify
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Runs (p : Schema.Program) (i : Nat) (f : Schema.Func) (b : Body)
    (args : List Int) (s : State) (v : Int) : Prop :=
  if hasLoop p then
    ∃ code, b.stmts.mapM (Loop.parse f) = some code ∧ Loop.Runs f b code args s v
  else Calls.Rec.Runs p i args (s,v)

def Correct (p : Schema.Program) : Prop :=
  ∀ i f, 5 ≤ i → p.entry ≠ some i → p.fns[i]? = some f →
    ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
      ∃ s v, Calls.Answer f b args s v ∧
        ∀ t w, Runs p i f b args t w ↔ t = s ∧ w = v

theorem outcomes {p : Schema.Program} (valid : (mode p).Checked p 32) : Correct p := by
  intro i f idx nonentry pos
  by_cases loops : hasLoop p = true
  · have ok : Loop.Checked p 32 := by simpa only [mode,if_pos loops,Mode.Checked] using valid
    have h := ok.2 i f pos
    rw [if_neg (Nat.not_lt.mpr idx),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at h
    have well := h.2
    obtain ⟨b,code,read,parsed,_⟩ := h.2
    refine ⟨b,read,?_⟩
    intro args adm
    obtain ⟨s,v,fit,post,frame,keep,only⟩ := Loop.outcome well read parsed adm
    have returned := ((only s v).mpr ⟨rfl,rfl⟩).2
    refine ⟨s,v,⟨returned,fit,post,frame,keep⟩,?_⟩
    intro t w
    simp only [Runs,if_pos loops,parsed,Option.some.injEq]
    constructor
    · rintro ⟨_,rfl,ran⟩
      exact (only t w).mp ran
    · intro final
      exact ⟨code,rfl,(only t w).mpr final⟩
  · have ok : Calls.Rec.Checked p 32 := by
      simpa only [mode,if_neg loops,Mode.Checked] using valid
    have h := ok.2 i f pos
    rw [if_neg (Nat.not_lt.mpr idx),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at h
    obtain ⟨_,b,read,_⟩ := h
    refine ⟨b,read,?_⟩
    intro args adm
    obtain ⟨s,v,answer,only⟩ := Calls.Rec.outcome ok idx nonentry pos read adm
    refine ⟨s,v,answer,?_⟩
    intro t w
    simpa only [Runs,if_neg loops,Prod.mk.injEq] using only (t,w)

/-- An actual decoding exists, all its ordinary functions have a body,
and every admitted call has exactly one possible terminal frame and value. -/
theorem total {k : DirectAffineGoal.Kernel} {x : Packet} (ok : Auto.check k x = true) :
    (∃ p, CoreBytes.Projected (packBytes x.core) Schema.decode p) ∧
      ∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q → Correct q := by
  obtain ⟨p,_,same,_,_,_,_,_,checked⟩ := Auto.sound ok
  refine ⟨⟨p,(same p).mpr rfl⟩,?_⟩
  intro q read
  cases (same q).mp read
  exact outcomes checked

#print axioms outcomes
#print axioms total
end Makoto.S1.CoreVC.Native.Auto
