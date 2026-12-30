import DataErasedMatch

/-! The same cursor relation is preserved by stack operations,
    suspension, returns, and every machine transition. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

inductive Together : Event Window → Event Window → Prop where
  | link {x y mark status} (state : Linked x y) : Together ⟨mark,status,x⟩ ⟨mark,status,y⟩

variable {k l : Spine Window} {c z : Config Window} {u v : List (Frame Window)}

theorem sameDepth (h : Frames u v) : u.length = v.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem update (h : Linked c z) (tail : Chain k l) :
    Linked (c.set k) (z.set l) := by
  cases h with | link live saved => cases live; exact .link (.link tail) saved

theorem move (h : Linked c z) (tail : Chain k l) (mark : Mark) :
    Together (moving mark c k) (moving mark z l) := .link (update h tail)

theorem actions (h : Linked c z) (b : Budget) (op : Raw.Op) :
    Together (act machine b c op) (act machine b z op) := by
  cases h with
  | link live saved =>
    cases live with
    | @link k l fid waited unlock stack =>
      cases op with
      | next | fault | switch => exact .link (.link (.link stack) saved)
      | enter => exact .link (.link (.link (.block (.same _) stack)) saved)
      | loop => exact .link (.link (.link (.loop _ _ _ stack)) saved)
      | jump d leave =>
        have target := jump stack leave d
        simp only [act]
        generalize unwind leave d k = r at target ⊢
        generalize unwind leave d l = t at target ⊢
        cases target with
        | both tail => exact .link (.link (.link tail) saved)
        | bad => exact .link (.link (.link stack) saved)
      | call =>
        simp only [act,sameDepth saved]
        split
        · exact .link (.link (.link stack) saved)
        · exact .link (.link (.link (.block (.same _) .nil)) (.cons (.link stack) saved))
      | ret =>
        cases saved with
        | nil => exact .link (.link (.link stack) .nil)
        | cons prev earlier => exact .link (.link prev earlier)

theorem phases (h : Linked c z) (tail : Chain k l) (b : Budget) (a : Advice)
    (loop : Loop) (ph : Phase) :
    Together (phaseStep machine b a c k loop ph) (phaseStep machine b a z l loop ph) := by
  cases h with
  | link live saved =>
    cases live with
    | link stack =>
      cases ph with
      | top =>
        simp only [phaseStep]
        split
        · exact .link (.link (.link stack) saved)
        · exact .link (.link (.link (.block (.same _) (.loop _ _ _ tail))) saved)
      | head =>
        simp only [phaseStep]
        split
        · exact .link (.link (.link stack) saved)
        split
        · exact .link (.link (.link (.block (.same _) (.loop _ _ _ tail))) saved)
        · exact .link (.link (.link tail) saved)
      | body => exact .link (.link (.link (.loop _ _ _ tail)) saved)

theorem projectedPhases (h : Linked c z) (tail : Chain k l) (b : Budget) (a : Advice)
    (loop : Loop) (ph : Phase) :
    Together (phaseStep machine b a c k loop ph) (phaseStep machine b a z l (repeatBody loop) ph) := by
  cases h with
  | link live saved =>
    cases live with
    | link stack =>
      cases ph with
      | top =>
        simp only [phaseStep]
        split
        · exact .link (.link (.link stack) saved)
        · exact .link (.link (.link (.block (.projected _) (.repeated _ _ _ tail))) saved)
      | head =>
        simp only [phaseStep]
        split
        · exact .link (.link (.link stack) saved)
        split
        · exact .link (.link (.link (.block (.projected _) (.repeated _ _ _ tail))) saved)
        · exact .link (.link (.link tail) saved)
      | body => exact .link (.link (.link (.repeated _ _ _ tail)) saved)

theorem play (h : Linked c z) (b : Budget) {x y : Raw.Op} (op : PairedPlan x y) :
    Together (act machine b c x) (act machine b z y) := by
  cases op with
  | same => exact actions h b _
  | iteration =>
    cases h with
    | link live saved =>
      cases live with
      | link stack => exact .link (.link (.link (.repeated _ _ _ stack)) saved)
  | entered =>
    cases h with
    | link live saved =>
      cases live with
      | link stack => exact .link (.link (.link (.block (.projected _) stack)) saved)

theorem present (h : Linked c z) (tail : Chain k l) (p : Program) (b : Budget) (a : Advice)
    {x y : Stmt} {x' y' : Window} (pairing : Slice x' y')
    (lock : locking y = locking x) (op : PairedPlan (plan p a x) (plan p a y)) :
    Together (fetch machine p b a c k (some (x,x'))) (fetch machine p b a z l (some (y,y'))) := by
  cases h with
  | link live saved =>
    cases live with
    | link stack =>
      simp only [fetch,lock]
      split
      · exact .link (.link (.link stack) saved)
      split
      · exact .link (.link (.link (.block pairing tail)) saved)
      · exact play (.link (.link (.block pairing tail)) saved) b op

theorem planned (p : Program) (a : Advice) (x : Stmt) :
    locking (slotOf x) = locking x ∧ PairedPlan (plan p a x) (plan p a (slotOf x)) := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | exact ⟨rfl,.same _⟩ | skip
  case If c left right =>
    refine ⟨rfl,?_⟩
    simp only [slotOf,plan,slotsOf_eq]
    split
    · exact .same _
    split <;> exact .entered _
  case While h c inv dec b flag =>
    refine ⟨rfl,?_⟩
    simp only [slotOf,slotsOf_eq,plan]
    exact .iteration ⟨site,h,c,inv,dec,b⟩
  case Switch o as => exact ⟨rfl,selected _ _ _ _ _ _⟩
  case Ghost g => cases g <;> exact ⟨rfl,.same _⟩

theorem next (h : Linked c z) (p : Program) (b : Budget) (a : Advice) :
    Together (step machine p b a c) (step machine p b a z) := by
  cases h with
  | link live saved =>
    cases live with
    | link stack =>
      cases stack with
      | nil => exact .link (.link (.link .nil) saved)
      | loop x q first tail => exact phases (.link (.link (.loop _ _ _ tail)) saved) tail b a x q
      | repeated x q first tail =>
        exact projectedPhases (.link (.link (.repeated _ _ _ tail)) saved) tail b a x q
      | @block w other k l cursor tail =>
        simp only [step,dispatch]
        cases cursor with
        | same =>
          cases machine.fetch w with
          | none => exact .link (.link (.link tail) saved)
          | some pair =>
            obtain ⟨x,v⟩ := pair
            exact present (.link (.link (.block (.same _) tail)) saved) tail p b a (.same _) rfl (.same _)
        | projected =>
          rw [mapped]
          cases machine.fetch w with
          | none => exact .link (.link (.link tail) saved)
          | some pair =>
            obtain ⟨x,v⟩ := pair
            simp only [Option.map_some]
            have ops := planned p a x
            exact present (.link (.link (.block (.projected _) tail)) saved) tail p b a
              (.projected _) ops.1 ops.2

#print axioms actions
#print axioms phases
#print axioms projectedPhases
#print axioms present
#print axioms next
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
