import DropFlow

/-! A declared linear struct owns a move obligation at its own path.
Its affine fields occupy different cells. Moving the aggregate transfers
both. Releasing all fields alone cannot transfer the wrapper. -/
namespace Makoto.S1.Drops.Linear

variable {layout : Layout} {s : Store} {h k : Holes} {p token : Path} {n : Nat}

-- A linear parent can become unavailable without becoming vacant.
def compress (linear : Bool) (h : Holes) (p : Path) (n : Nat) : Option Holes := do
  let out ← collapse h p n
  if linear then return ⟨out.possible,clearBelow p h.definite⟩
  else return out

theorem compressed {linear : Bool} (typed : linear = false → Subtree layout p n)
    (ok : compress linear h p n = some k) (input : Models layout h s) :
    Models layout k s := by
  cases linear
  · exact collapsed (typed rfl) (by simpa [compress] using ok) input
  · simp only [compress,collapse,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,ite_true] at ok
    obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := ok
    constructor
    · intro q m off
      obtain ⟨r,hit,below⟩ := input.possible q m off
      by_cases d : p <+: r
      · exact ⟨p,List.mem_cons_self,d.trans below⟩
      · exact ⟨r,List.mem_cons_of_mem _ (clear_iff.mpr ⟨hit,d⟩),below⟩
    · rintro q m ⟨r,hit,below⟩
      exact input.definite q m ⟨r,(clear_iff.mp hit).1,below⟩
    · exact input.balance
    · intro q hit
      obtain ⟨r,d⟩ := clear_iff.mp hit
      exact List.mem_cons_of_mem _ (clear_iff.mpr ⟨input.included r,d⟩)

-- Any incoming edge without a move suffices. The other edge can even
-- have moved the wrapper successfully.
inductive Owed (layout : Layout) (token : Path) : Holes → Store → Prop
  | start : Owed layout token full initial
  | drop {h : Holes} {s : Store} {p : Path} (prev : Owed layout token h s) (affine : ¬ p <+: token)
      (ok : clear h p = true) :
      Owed layout token (after h p .release) (change s p .release)
  | write {h : Holes} {s : Store} {p : Path} (prev : Owed layout token h s) (ok : refillable h p = true) :
      Owed layout token (after h p .install) (change s p .install)
  | fold {h : Holes} {s : Store} {p : Path} {n : Nat} {k : Holes} {linear : Bool} (prev : Owed layout token h s)
      (typed : linear = false → Subtree layout p n) (ok : compress linear h p n = some k) :
      Owed layout token k s
  | left {h : Holes} {s : Store} (prev : Owed layout token h s) (other : Holes) : Owed layout token (merge h other) s
  | right {h : Holes} {s : Store} (prev : Owed layout token h s) (other : Holes) : Owed layout token (merge other h) s

theorem preserved (trace : Owed layout token h s) :
    Models layout h s ∧ (s token).live = true := by
  induction trace with
  | start => exact ⟨initialized,rfl⟩
  | drop _ affine ok ih => exact ⟨changed ih.1 ok,by simpa [change,affine] using ih.2⟩
  | write _ ok ih =>
    refine ⟨changed ih.1 ok,?_⟩
    simp only [change]
    split
    · rfl
    · exact ih.2
  | fold _ typed ok ih => exact ⟨compressed typed ok ih.1,ih.2⟩
  | left _ _ ih => exact ⟨merged (.inl ih.1),ih.2⟩
  | right _ _ ih => exact ⟨merged (.inr ih.1),ih.2⟩

theorem blocked (trace : Owed layout token h s) (cell : token ∈ layout) (ancestor : p <+: token) :
    refillable h p = false ∧ maybe h p = true := by
  obtain ⟨input,on⟩ := preserved trace
  have absent : p ∉ h.definite := by
    intro m
    exact Bool.noConfusion (on.symm.trans (input.definite token cell ⟨p,m,ancestor⟩))
  simp [refillable,maybe,absent]

theorem outstanding {own : Path → Bool} (trace : Owed layout token h s)
    (cell : token ∈ layout) (owned : own token = true) :
    returned layout own h = false := by
  obtain ⟨input,on⟩ := preserved trace
  cases eq : returned layout own h with
  | false => rfl
  | true =>
    have live := (accounted input eq token cell).1
    simp [owned,on] at live

def root : Path := [0]
def ticket : Path := [0,0]
def payload : Path := [0,0,0]
def cells : Layout := [ticket,payload]

-- The old child-only rule gave a false certificate of vacancy. An
-- actual execution returns with the field gone but the wrapper live.
def old : Holes := (collapse (after full payload .release) ticket 1).getD full

theorem leak :
    let c : Body := .seq (.act (.checked (step cells payload .release))) (.ret fun _ => ())
    returned cells (fun _ => true) old = true ∧
    ∃ s g, Run (program cells full c (fun _ => true)) c initial s (.ret ()) g ∧
      (s payload).live = false ∧ (s ticket).live = true ∧ ¬ Settled cells (fun _ => true) s := by
  let t := change initial payload .release
  refine ⟨by decide, t,_,.seq (.act (t := t) rfl) .ret,rfl,rfl,?_⟩
  intro done
  have off : (t ticket).live = false := (done ticket (by decide)).1
  contradiction

theorem overwrite :
    refillable old ticket = true ∧
    step cells ticket .install (change initial payload .release) =
      .error ⟨0,0,"invalid-owner",1⟩ := ⟨by decide,rfl⟩

-- The focused validator probe uses a one-field Ticket, optionally
-- nested inside an affine declaration, and two variants with a Bool
-- sibling. The sibling prevents its parent from collapsing.
def arm (shape action : Nat) : Option Holes :=
  let wrapper := if shape < 3 then root else ticket
  match action with
  | 0 => some full
  | 1 => do
    let h := after full (wrapper ++ [0]) .release
    let nested := (compress true h wrapper (if shape == 2 then 2 else 1)).getD h
    if shape < 3 then return nested
    return (compress false nested root (if shape == 4 then 2 else 1)).getD nested
  -- The two-step Unpack(Move x) and Drop(payload) consumes both
  -- obligations. A direct Drop(x) has no rule.
  | 2 => if shape == 0 then some (after full root .release) else none
  | _ => none

def probe (shape yes no last : Nat) : Bool :=
  let verdict := do
    let l ← arm shape yes
    let r ← arm shape no
    let h := merge l r
    if shape == 0 then return !maybe h root
    if shape == 5 then
      if last == 0 then return !maybe h root
      guard (clear h root)
      return !maybe (after h root .release) root
    if last == 0 then return clear h root
    let dst := match last with
      | 1 => if shape < 3 then ticket else payload
      | 2 => root
      | _ => ticket
    guard (refillable h dst)
    return clear (after h dst .install) root
  verdict.getD false

theorem controls :
    probe 0 1 2 0 = false ∧ probe 0 2 2 0 = true ∧ probe 0 3 3 0 = false ∧
    probe 1 1 1 2 = false ∧ probe 2 1 1 1 = true ∧ probe 3 1 1 2 = false ∧
    probe 4 1 1 3 = false ∧ probe 5 1 1 0 = false ∧ probe 5 0 0 1 = true := by decide +kernel

-- Instantiate the general rule through a conditional move and an
-- affine outer declaration. The wrapper marker is a child of the outer
-- declaration but not of itself.
theorem nested :
    let state := merge ((arm 3 1).getD full) (after full root .release)
    maybe state root = true ∧ refillable state root = false ∧
    returned cells (fun _ => true) state = false := by
  let t := change initial payload .release
  have sub : Subtree cells root 1 := by
    intro q m _
    simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨ticket,by decide,List.prefix_rfl⟩
    · exact ⟨ticket,by decide,by decide⟩
  have dropped : Owed cells ticket (after full payload .release) t :=
    .drop .start (by decide) rfl
  have inner : Owed cells ticket ⟨[ticket],[]⟩ t :=
    .fold (linear := true) (p := ticket) (n := 1) dropped (by simp) rfl
  have outer : Owed cells ticket ((arm 3 1).getD full) t :=
    .fold (linear := false) (p := root) (n := 1) inner (fun _ => sub) rfl
  have edge := outer.left (after full root .release)
  have owes := blocked (p := root) edge (by decide) (by decide)
  exact ⟨owes.2,owes.1,outstanding edge (by decide) rfl⟩

theorem consumed :
    let body : Body := .seq (.act (.checked (step cells root .release))) (.ret fun _ => ())
    ∃ r, Checks cells full body r ∧ Complete cells (fun _ => true) r := by
  have moved := atom (layout := cells) (h := full) (p := root) (action := .release) rfl
  refine ⟨_,moved.seq rfl exit,?_⟩
  intro x k hit
  by_cases next : x = .next
  · simp [seq,one,next] at hit
  by_cases ret : x = .ret ()
  · subst x
    simp [seq,one,join] at hit
    exact ⟨rfl,by subst k; decide⟩
  · simp [seq,one,join,next,ret] at hit

end Makoto.S1.Drops.Linear
