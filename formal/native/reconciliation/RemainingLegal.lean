import RemainingAll
namespace NiuePay.RemainingLegal
open ExecutionWrites RemainingSupport RemainingComputed InnerChain
open InnerHandlers InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

def duplicateID : Fin 3909 := 228
def rotationID : Fin 3909 := 1753

def labels :=
  (InnerJoin.labels [decoder duplicateID,decoder rotationID]).map fun x =>
    (x.decoder,x.ordinal,x.target)

theorem all_calls : labels = RemainingSpecial.targets.map RemainingEffect.Binding.label := by rfl

def width (f : Frame) := ((winner f t3.events 0).map Prod.snd).getD 0

def rotationTest (k : Nat) :=
  let p := rep (rotWord k)
  if test (eval p false InnerPaths.e41) then decide (k < 8)
  else decide (8 ≤ k ∧ angle p ≤ width p ∧ angle p = 2 * width p - (k : Int))

def segmentTest (k : Nat) :=
  let p := rep (k*2^16)
  if test (eval p false InnerPaths.e94) then k % 16 == 0
  else decide (k % 16 ≠ 0)

theorem rotations : (List.range 128).all rotationTest = true := by decide +kernel
theorem segments : (List.range 32).all segmentTest = true := by decide +kernel

theorem legalTurn (f : Frame) (allowed : test (eval f false InnerPaths.e41) = false) :
    8 ≤ rotKey f.word ∧ 0 < angle f ∧ angle f ≤ width f ∧
    angle f = 2 * width f - (rotKey f.word : Int) := by
  have lt : rotKey f.word < 128 := by unfold rotKey segKey; omega
  have legal := List.all_eq_true.mp rotations _ (List.mem_range.mpr lt)
  have fields := rot_same f
  have mapped := eval_eq fields InnerPaths.e41 (by decide)
  rw [mapped] at allowed
  have result := winner_eq fields t3.events 0 (by decide +kernel)
  have convert : width f = width (rep (rotWord (rotKey f.word))) := by
    unfold width
    rw [result]
  simp only [rotationTest,allowed,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at legal
  rw [angle_eq,convert]
  exact ⟨legal.1,positive _,legal.2⟩

theorem legalSegment (f : Frame) (allowed : test (eval f false InnerPaths.e94) = false) :
    segKey f.word % 16 ≠ 0 := by
  have lt : segKey f.word < 32 := Nat.mod_lt _ (by decide)
  have legal := List.all_eq_true.mp segments _ (List.mem_range.mpr lt)
  rw [eval_eq (seg_same f) InnerPaths.e94 (by decide)] at allowed
  simpa only [segmentTest,allowed,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] using legal

variable {α : Type}

def input (a : Environment α) := InnerJoin.inputs a.regs (lengths a)

theorem dupHit (a : Environment α) (s t : InnerPaths.Store (World α)) (i : Nat)
    (hit : InnerEntry.run a duplicateID s true = (t,.out (.call i))) :
    let f := InnerLengths.frame (input a)
    segKey f.word % 16 ≠ 0 ∧
    ∃ j l x y, observe f false t7 = some (j,.number x) ∧
      observe f false t8 = some (l,.number y) ∧ x.toNat ∈ InnerEffects.sizes ∧
      y.toNat < 128 / x.toNat := by
  have path := (InnerEntry.selected_path _ _ _ _ _ hit).1
  have no := RemainingExtension.failed _ _ _ _ InnerPaths.e94 path (by rfl)
  exact ⟨legalSegment _ no,segment _⟩

theorem xarHit (a : Environment α) (s t : InnerPaths.Store (World α)) (i : Nat)
    (hit : InnerEntry.run a rotationID s true = (t,.out (.call i))) :
    let f := InnerLengths.frame (input a)
    8 ≤ rotKey f.word ∧ 0 < angle f ∧ angle f ≤ width f ∧
      angle f = 2 * width f - (rotKey f.word : Int) ∧
      InnerLengths.run false InnerLengths.sail3 (width f)
        (InnerLengths.current (input a) false false).2 = .call i := by
  obtain ⟨path,selected⟩ := InnerEntry.selected_path _ _ _ _ _ hit
  have no := RemainingExtension.failed _ _ _ _ InnerPaths.e41 path (by rfl)
  obtain ⟨legal,lo,hi,formula⟩ := legalTurn (InnerLengths.frame (input a)) no
  exact ⟨legal,lo,hi,formula,selected⟩

#print axioms all_calls
#print axioms rotations
#print axioms segments
#print axioms legalTurn
#print axioms legalSegment
#print axioms dupHit
#print axioms xarHit
end
end NiuePay.RemainingLegal
