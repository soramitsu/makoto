import HostCellUnwrap

/-! The overlap check covers ordinary locals. In the auxiliary frame the
    optional and both intermediate slots are empty after a successful move.
    A denial preserves every other slot except the specified drop. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget} {q : Node obs}
  {k : Tasks.Kind} {ctrl : Raw.Config Raw.Window} {h : Handle}
  {s : Makoto.S1.Frame} {j : Nat}

private theorem readGranted (has : s j = some (.optional (some (wrapped h)))) :
    Makoto.S1.operand s (.move j) =
      some (.optional (some (wrapped h)),setSlot s j none) := by
  rw [Makoto.S1.operand,readSlot,has]
  cases h with | mk _ kind _ => cases kind <;> rfl

private theorem readDenied (has : s j = some (.optional none)) :
    Makoto.S1.operand s (.move j) = some (.optional none,setSlot s j none) := by
  rw [Makoto.S1.operand,readSlot,has]
  rfl

private theorem localTyped (typed : h.kind = k) (pos : 0 < h.id) :
    localKind k (wrapped h) = true := by
  subst k
  cases h with | mk _ kind _ => cases kind <;> exact decide_eq_true pos

private theorem bound (x : Makoto.S1.Value) (i : Nat) (vacant : s (i+2) = none) :
    Switch.install (.move i) (.bind 1 [some (i+2)]) (.optional (some x)) s =
      some (setSlot s (i+2) (some x)) := by
  rw [Switch.install,if_neg (by simp [Switch.targets]),Switch.targets,Switch.fields,Switch.bindFields]
  refine (if_neg ?_).trans rfl
  change ¬ (some (i+2) ∈ ([] : List (Option Nat)) ∨
    (match s (i+2) with | none => true | some old => old.allowed .copy) = false)
  simp [vacant]

private theorem moved (h : Handle) (site dst : Nat) (vacant : s j = none) :
    moveFrame (setSlot s j (some (wrapped h))) site dst j = some (setSlot s dst (some (wrapped h))) := by
  have take := SharedCells.moved (s := setSlot s j (some (wrapped h))) (h := h) (i := j) (if_pos rfl)
  have clean : setSlot (setSlot s j (some (wrapped h))) j none = s := by
    funext i
    by_cases eq : i = j <;> simp [setSlot,eq,vacant]
  rw [clean] at take
  simp [moveFrame,execute,eval,need,take]
  rfl

private theorem sepEmpty (sep : Separate q) (has : q.aux j = some (.optional none)) :
    ((store q).locals[j]? == some Raw.Full.empty) = true :=
  beq_iff_eq.mpr (sep j (by rw [has]; rfl))

theorem unwrapOk (path : unwrapPath p b q k true = some ctrl) (sep : Separate q)
    (has : q.aux (optionSlot k) = some (.optional (some (wrapped h))))
    (typed : h.kind = k) (pos : 0 < h.id)
    (bind : hole q (optionSlot k+2) = true) (tmp : hole q (optionSlot k+1) = true)
    (dst : hole q (optionSlot k+3) = true) :
    unwrap p b q k = some (installed q ctrl k h,none) ∧ Separate (installed q ctrl k h) := by
  let i := optionSlot k
  have clear : ((store q).locals[i]? == some Raw.Full.empty) = true :=
    beq_iff_eq.mpr (sep i (by rw [show i = optionSlot k from rfl,has]; rfl))
  have bv : q.aux (i+2) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp bind).2
  have tv : q.aux (i+1) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp tmp).2
  have free : setSlot q.aux i none (i+2) = none := (slot_frame _ _ (by omega)).trans bv
  have openTmp : setSlot q.aux i none (i+1) = none := (slot_frame _ _ (by omega)).trans tv
  have selected : Switch.acceptsPattern (.bind 1 [some (i+2)]) (.optional (some (wrapped h))) = true := rfl
  have here : setSlot (setSlot q.aux i none) (i+2) (some (wrapped h)) (i+2) =
      some (wrapped h) := if_pos rfl
  dsimp only [i] at clear free openTmp selected here
  constructor
  · simp only [unwrap,readGranted has,clear,selected,if_true,bind,tmp,dst,Bool.and_true,
      guard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,bound (wrapped h) (optionSlot k) free,
      here,localTyped typed pos,path,moved h _ _ free,moved h _ _ openTmp]
    rfl
  · intro l seen
    by_cases dest : l = optionSlot k + 3
    · subst l
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp dst).1
    by_cases src : l = optionSlot k
    · simp [installed,setSlot,src] at seen
    exact sep l (by simpa only [installed,setSlot,if_neg dest,if_neg src] using seen)

theorem unwrapDenied (path : unwrapPath p b q k false = some ctrl) (sep : Separate q)
    (has : q.aux (optionSlot k) = some (.optional none))
    (prior : k = .atomic → ∃ h : Handle, q.aux 12 = some (wrapped h) ∧ h.kind = .mutex ∧ 0 < h.id) :
    unwrap p b q k = some (denied q ctrl k,some (number 2 .U8)) ∧ Separate (denied q ctrl k) := by
  have no : Switch.acceptsPattern (.bind 1 [some (optionSlot k+2)]) (.optional none) = false := rfl
  have install : Switch.install (.move (optionSlot k)) .none (.optional none)
      (setSlot q.aux (optionSlot k) none) = some (setSlot q.aux (optionSlot k) none) := rfl
  constructor
  · simp only [unwrap,sepEmpty sep has,readDenied has,no,Bool.false_eq_true,if_false,if_true,
      guard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,install,path]
    cases k with
    | mutex => rfl
    | atomic =>
      obtain ⟨m,saved,kind,pos⟩ := prior rfl
      have clear : ((store q).locals[12]? == some Raw.Full.empty) = true :=
        beq_iff_eq.mpr (sep 12 (by rw [saved]; rfl))
      have still : setSlot q.aux (optionSlot .atomic) none 12 = some (wrapped m) :=
        (slot_frame _ _ (by decide)).trans saved
      simp only [clear,if_true,Option.bind_some,
        still,localTyped kind pos,SharedCells.dropped still]
      rfl
  · intro l seen
    apply sep
    cases k with
    | mutex =>
      by_cases eq : l = 9
      · simp [denied,optionSlot,setSlot,eq] at seen
      simpa only [denied,optionSlot,setSlot,if_neg eq] using seen
    | atomic =>
      by_cases x : l = 12
      · simp [denied,setSlot,x] at seen
      by_cases y : l = optionSlot .atomic
      · simp [denied,optionSlot,setSlot,y] at seen
      simpa only [denied,setSlot,if_neg x,if_neg y] using seen

#print axioms unwrapOk
#print axioms unwrapDenied
end Makoto.S1.HostLive.StaticFlow.CellStep
