import HostRegistryTransit

/-! Discharge the predicate transfer against the actual stack updates,
    for every cursor and every scheduler seed. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

open Schema
variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {op : Op} {e : Raw.Event C}

def Backed (x : System C V) := Valid (fun i => (x.stack i).isSome) x.pool

theorem current (ok : Backed x) : ∃ y, x.stack x.pool.current.id = some y :=
  Option.isSome_iff_exists.mp (head.mp ok).2.2.2.2.1

theorem waiting (ok : Backed x) (t : Thread Unit V) (mem : t ∈ x.pool.rest)
    (unfinished : t.status.result = none) :
    t.status.id ≠ x.pool.current.id ∧ ∃ y, x.stack t.status.id = some y := by
  obtain ⟨_,unique,_,_,_,others⟩ := head.mp ok
  constructor
  · intro eq
    exact unique (List.mem_map.mpr ⟨t,mem,eq⟩)
  · exact Option.isSome_iff_exists.mp ((others.2 t mem).2.2 unfinished)

theorem start (fid : Nat) (seed : Seed) (ok : (Raw.beginAt cur p fid).isSome) :
    Backed (initial cur p fid seed : System C V) := by
  apply head.mpr
  exact ⟨rfl,by simp [initial,ids],by change 0 < 1; decide,by change 1 < 2; decide,ok,by simp [initial,Listed,ids]⟩

variable [DecidableEq V]

def Born (cur : Raw.Cursor C) (p : Program) (c : Codes V) (x : System C V) (a : Answer V)
    (op : Op) (e : Raw.Event C) :=
  ∀ fid, op = .spawn fid → (commit cur p c x a op e).pool.next ≠ x.pool.next →
    (Raw.beginAt cur p fid).isSome = true

theorem committed (ok : Backed x) (birth : Born cur p c x a op e)
    (live : (commit cur p c x a op e).pool.stop = .live) : Backed (commit cur p c x a op e) := by
  let t := {x.pool with spent := e.state.ticks}
  let out := transit c t a op e.status e.mark
  apply transition (P := fun i => (x.stack i).isSome) c t a op e.status e.mark ok live
  · intro i different lt prev
    change (stacks cur p x op out e i).isSome = true
    change i < x.pool.next at lt
    change e.status = .returned → i ≠ x.pool.current.id at different
    unfold stacks
    split
    · rename_i main
      rw [if_neg (fun ret => different ret main)]
      rfl
    · cases op <;> first | exact prev | simp [Nat.ne_of_lt lt,prev]
  · intro fid atSpawn grant
    have early := (head.mp ok).2.2.2.1
    have room : out.next ≠ x.pool.next := grant
    change (stacks cur p x op out e x.pool.next).isSome = true
    unfold stacks
    rw [if_neg (Nat.ne_of_gt early)]
    have begins := birth fid atSpawn grant
    rw [atSpawn]
    simp [room,begins]

def Launch (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (x : System C V) (a : Answer V) :=
  x.pool.stop = .live → ∀ y, x.stack x.pool.current.id = some y →
    let op := command cur p y
    let e := Raw.step cur p b (advise x.pool a op) {y with ticks := x.pool.spent}
    Born cur p c x a op e

theorem tickBacked (ok : Backed x) (birth : Launch cur p b c x a)
    (live : (tick cur p b c x a).pool.stop = .live) : Backed (tick cur p b c x a) := by
  obtain ⟨y,found⟩ := current ok
  cases h : x.pool.stop with
  | live =>
    simp only [tick,h,found] at live ⊢
    exact committed ok (birth h y found) live
  | _ => simp [tick,h] at live

def Births (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (x : System C V) : List (Answer V) → Prop
  | [] => True
  | a :: xs => Launch cur p b c x a ∧ Births cur p b c (tick cur p b c x a) xs

theorem runBacked (ok : Backed x) {xs : List (Answer V)} (births : Births cur p b c x xs)
    (live : (run cur p b c x xs).pool.stop = .live) : Backed (run cur p b c x xs) := by
  induction xs generalizing x with
  | nil => exact ok
  | cons a xs ih =>
    change (run cur p b c (tick cur p b c x a) xs).pool.stop = .live at live
    have next : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro gone
      rw [stopped _ _ _ _ _ _ gone] at live
      contradiction
    exact ih (tickBacked ok births.1 next) births.2 live

#print axioms current
#print axioms waiting
#print axioms start
#print axioms committed
#print axioms tickBacked
#print axioms runBacked
end Makoto.S1.Cooperative.Network.Registry
