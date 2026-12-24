import DropFlow

/-! The validator probe builds one two-level struct containing three
vectors. A pair of drops can collapse into one vacant nested struct.
In the refill cases an extra non-owning tag keeps the root present. -/
namespace Makoto.S1.Drops.Cases

def root : Path := [0]
def pair : Path := [0,0]
def left : Path := [0,0,0]
def right : Path := [0,0,1]
def tail : Path := [0,1]
def layout : Layout := [left,right,tail]

theorem pair_layout : Subtree layout pair 2 := by
  intro q m d
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨left,by decide,List.prefix_rfl⟩
  · exact ⟨right,by decide,List.prefix_rfl⟩
  · exact (show ¬ pair <+: tail by decide) d |>.elim

theorem root_layout : Subtree layout root 2 := by
  intro q m _
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨pair,by decide,by decide⟩
  · exact ⟨pair,by decide,by decide⟩
  · exact ⟨tail,by decide,List.prefix_rfl⟩

def fold (h : Holes) (p : Path) : Holes := (collapse h p 2).getD h

def normalize (refill : Bool) (h : Holes) : Holes :=
  let nested := fold h pair
  if refill then nested else fold nested root

variable {refill : Bool} {h k : Holes} {ps : List Path} {a : Action}
    {s t : Store} {x : Flow Unit} {g : Prop}

private theorem folded {p : Path} (typed : Subtree layout p 2)
    (input : Models layout h s) : Models layout (fold h p) s := by
  unfold fold
  cases eq : collapse h p 2 with
  | none => exact input
  | some _ => exact collapsed typed eq input

theorem normalized (input : Models layout h s) : Models layout (normalize refill h) s := by
  have nested := folded pair_layout input
  unfold normalize
  split
  · exact nested
  · exact folded root_layout nested

def advance (refill : Bool) (a : Action) : List Path → Holes → Option Holes
  | [], start => some start
  | p :: rest, start =>
    if allowed start p a then advance refill a rest (normalize refill (after start p a))
    else none

def steps (a : Action) : List Path → Body
  | [] => .skip
  | p :: rest => .seq (.act (.checked (step layout p a))) (steps a rest)

theorem steps_ok (ok : advance refill a ps h = some k) :
    Checks layout h (steps a ps) (one .next k) := by
  induction ps generalizing h with
  | nil => cases ok; exact skip
  | cons p ps ih =>
    rw [advance] at ok
    split at ok
    case isFalse => contradiction
    rename_i allowedHere
    have first := atom (layout := layout) allowedHere
    have rest : Checks layout (after h p a) (steps a ps) (one .next k) := by
      intro prog caller mode Q next t input
      exact ih ok prog caller mode Q next t (normalized input)
    have both := first.seq rfl rest
    have eq : seq (one .next (after h p a)) (one .next k) = one .next k := by
      funext x
      by_cases e : x = .next <;> simp [seq,one,e,join]
    rw [eq] at both
    exact both

def selected (mask : Nat) : List Path :=
  (if mask.testBit 0 then [left] else []) ++
  (if mask.testBit 1 then [right] else []) ++
  (if mask.testBit 2 then [tail] else [])

def targets (refill : Bool) (mask : Nat) : List Path :=
  if refill && mask.testBit 0 && mask.testBit 1 then
    pair :: (if mask.testBit 2 then [tail] else [])
  else selected mask

def action (refill : Bool) : Action := if refill then .install else .release

def probe (refill : Bool) (yes no last : Nat) : Bool :=
  let accepted := do
    let l ← advance refill .release (selected yes) full
    let r ← advance refill .release (selected no) full
    let m ← advance refill (action refill) (targets refill last) (merge l r)
    return returned layout (fun _ => !refill) m
  accepted.getD false

def body (refill : Bool) (yes no last : Nat) (test : Store → Bool) : Body :=
  .seq (.branch test (steps .release (selected yes)) (steps .release (selected no)))
    (.seq (steps (action refill) (targets refill last)) (.ret fun _ => ()))

theorem checked {yes no last : Nat} (test : Store → Bool)
    (ok : probe refill yes no last = true) :
    ∃ r, Checks layout full (body refill yes no last test) r ∧
      Complete layout (fun _ => !refill) r := by
  unfold probe at ok
  cases l : advance refill .release (selected yes) full <;> rw [l] at ok
  case none => contradiction
  cases r : advance refill .release (selected no) full <;> rw [r] at ok
  case none => contradiction
  rename_i b
  have arms := Checks.branch test (steps_ok l) (steps_ok r)
  rename_i a
  have ready : branch (one .next a) (one .next b) .next = some (merge a b) := by
    simp [branch,one,join]
  cases e : advance refill (action refill) (targets refill last) (merge a b) with
  | none => simp [e] at ok
  | some k =>
    simp [e] at ok
    have closing := (steps_ok e).seq rfl exit
    refine ⟨_,arms.seq ready closing,?_⟩
    intro x u reached
    by_cases eq : x = .ret ()
    · subst x
      simp [seq,branch,one,join] at reached
      exact ⟨rfl,reached ▸ ok⟩
    · by_cases next : x = .next <;> simp [seq,branch,one,join,eq,next] at reached

theorem execution {yes no last : Nat} {test : Store → Bool}
    (ok : probe refill yes no last = true)
    (run : Run (program layout full (body refill yes no last test) (fun _ => !refill))
      (body refill yes no last test) initial t x g) :
    g ∧ (x = .cut ∨ x = .ret () ∧ Settled layout (fun _ => !refill) t) := by
  obtain ⟨_,proof,done⟩ := checked test ok
  exact safe proof done initialized run

theorem controls : probe false 1 2 4 = false ∧ probe true 1 0 1 = false ∧
    probe true 1 1 1 = true ∧ probe false 3 3 4 = true := by decide +kernel

-- Both programs used to pass validation. Construct a bad execution
-- independently of the static verdict in each case.
theorem leak :
    let c := body false 1 2 4 (fun _ => true)
    ∃ s g, Run (program layout full c (fun _ => true)) c initial s (.ret ()) g ∧
      (s right).live = true ∧ ¬Settled layout (fun _ => true) s := by
  let l := change initial left .release
  let t := change l tail .release
  refine ⟨t,_,.seq (.yes rfl (.seq (.act (t := l) rfl) .skip))
    (.seq (.seq (.act (t := t) rfl) .skip) .ret),rfl,?_⟩
  intro done
  have off : (t right).live = false := (done right (by decide)).1
  contradiction

theorem overwrite :
    let c := body true 1 0 1 (fun _ => false)
    ∃ g, Run (program layout full c (fun _ => false)) c initial initial
      (.fault ⟨0,0,"invalid-owner",1⟩) g := by
  refine ⟨_,.seq (.no rfl .skip) (.stop (.stop (.error rfl) ?_) ?_)⟩ <;> simp

end Makoto.S1.Drops.Cases
