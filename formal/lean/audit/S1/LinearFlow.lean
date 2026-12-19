import LinearSlots

/-! Ownership is checked even on paths whose scalar guards are false.
Every finite sequence of branch choices, loop rounds and call replies
must avoid a failed transfer. Every normal return drains the frame. -/
namespace Makoto.S1.Linear

abbrev Stack := List Live

inductive Plan where
  | atom (a : Action)
  | finish
  | seq (a b : Plan)
  | either (a b : Plan)
  | loop (round : Plan)
  | brk (depth : Nat)
  | cont (depth : Nat)
  deriving DecidableEq

def idle := Plan.atom (.send [] none)

def same (xs ys : Live) := xs.all ys.contains && ys.all xs.contains

def merge : Option Live → Option Live → Option (Option Live)
  | none, r => some r
  | l, none => some l
  | some xs, some ys => if same xs ys then some (some xs) else none

def check : Plan → Stack → Live → Option (Option Live)
  | .atom a, _, xs => some <$> transfer a xs
  | .finish, _, xs => if xs.isEmpty then some none else none
  | .seq a b, k, xs => do
    let some ys ← check a k xs | none
    check b k ys
  | .either a b, k, xs => do
    merge (← check a k xs) (← check b k xs)
  | .loop c, k, xs => do
    let out ← check c (xs :: k) xs
    guard (out.all (same xs))
    return some xs
  | .brk d, k, xs | .cont d, k, xs => do
    guard (same xs (← k[d]?))
    return none

-- A failed action is an explicit observation. The conditional and the
-- response of a callee range over both arms and all payloads.
inductive Walk : Plan → Frame → Frame → Flow Unit → Prop where
  | cut {a s} : Walk a s s .cut
  | act {a s t v} (run : applyAction s v a = some t) : Walk (.atom a) s t .next
  | stuck {a s v} (run : applyAction s v a = none) :
      Walk (.atom a) s s (.fault ⟨0,0,"invalid-owner",1⟩)
  | done {s} : Walk .finish s s (.ret ())
  | seq {a b s t u x} (l : Walk a s t .next) (r : Walk b t u x) : Walk (.seq a b) s u x
  | stop {a b s t x} (l : Walk a s t x) (h : x ≠ .next) : Walk (.seq a b) s t x
  | yes {a b s t x} (l : Walk a s t x) : Walk (.either a b) s t x
  | no {a b s t x} (r : Walk b s t x) : Walk (.either a b) s t x
  | brk {s d} : Walk (.brk d) s s (.brk d)
  | cont {s d} : Walk (.cont d) s s (.cont d)
  | again {c s t u x y} (l : Walk c s t x) (h : back x = true)
      (r : Walk (.loop c) t u y) : Walk (.loop c) s u y
  | leave {c s t x} (l : Walk c s t x) (h : back x = false) :
      Walk (.loop c) s t (unwind x)

def At (out : Option Live) (s : Frame) := ∃ xs, out = some xs ∧ Owns xs s

def Exit (k : Stack) (out : Option Live) (t : Frame) : Flow Unit → Prop
  | .next => At out t
  | .ret _ => Owns [] t
  | .brk d | .cont d => At k[d]? t
  | .cut => True
  | .fault _ => False

variable {xs ys : Live} {s t : Frame} {k : Stack} {a b r : Option Live} {x : Flow Unit}

theorem Owns.same_slots (h : Owns xs s) (eq : same xs ys = true) : Owns ys s := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at eq
  exact fun i => ⟨fun m => (h i).1 (eq.2 i m),fun m => (h i).2 fun hx => m (eq.1 i hx)⟩

theorem Exit.lift (ok : Exit k a t x) (incl : At a t → At b t) : Exit k b t x := by
  cases x with
  | next => exact incl ok
  | _ => exact ok

theorem merge_sound (done : merge a b = some r) :
    (At a t → At r t) ∧ (At b t → At r t) := by
  cases a <;> cases b <;> simp [merge,At] at done ⊢
  all_goals try subst r; simp
  obtain ⟨eq,rfl⟩ := done
  simp
  intro h
  exact h.same_slots (by simpa [same,Bool.and_comm] using eq)

private theorem sequence {p q : Plan} (ok : check (.seq p q) k xs = some r) :
    ∃ ys, check p k xs = some (some ys) ∧ check q k ys = some r := by
  rw [check] at ok
  obtain ⟨_|ys,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  · contradiction
  exact ⟨ys,h,ok⟩

private theorem round {p : Plan} (ok : check (.loop p) k xs = some r) :
    r = some xs ∧ ∃ out, check p (xs :: k) xs = some out ∧ out.all (same xs) = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨out,a,_,g,rfl⟩ := ok
  exact ⟨rfl,out,a,by simpa [guard] using g⟩

private theorem jump {d : Nat} (h : Owns xs s)
    (j : (do guard (same xs (← k[d]?)); return none : Option (Option Live)) = some r) :
    At k[d]? s := by
  obtain ⟨ys,found,j⟩ := Option.bind_eq_some_iff.mp j
  obtain ⟨_,eq,_⟩ := Option.bind_eq_some_iff.mp j
  exact ⟨ys,found,h.same_slots (by simpa [guard] using eq)⟩

theorem walk_safe {p : Plan} (run : Walk p s t x) (ok : check p k xs = some r)
    (live : Owns xs s) : Exit k r t x := by
  induction run generalizing k xs r with
  | cut => trivial
  | @act a s t v run =>
    obtain ⟨ys,step,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨u,exec,out⟩ := transfer_exec step live v
    cases Option.some.inj (exec.symm.trans run)
    exact ⟨_,rfl,out⟩
  | @stuck a s v run =>
    obtain ⟨ys,step,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,exec,_⟩ := transfer_exec step live v
    rw [run] at exec
    contradiction
  | done =>
    rw [check] at ok
    split at ok
    · rename_i empty
      simp at empty
      subst xs
      exact live
    · contradiction
  | seq _ _ l right =>
    obtain ⟨_,first,next⟩ := sequence ok
    obtain ⟨_,eq,state⟩ := l first live
    cases eq
    exact right next state
  | stop _ stop left =>
    obtain ⟨_,first,_⟩ := sequence ok
    have h := left first live
    cases ‹Flow Unit› <;> first | exact h | contradiction
  | yes _ left =>
    rw [check] at ok
    obtain ⟨_,l,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact (left l live).lift (merge_sound ok).1
  | no _ right =>
    rw [check] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,r,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact (right r live).lift (merge_sound ok).2
  | brk => exact jump live (by rwa [check] at ok)
  | cont => exact jump live (by rwa [check] at ok)
  | @again c s t u x y _ backEdge _ l right =>
    obtain ⟨_,out,first,stable⟩ := round ok
    have h := l first live
    refine right ok ?_
    cases x with
    | next =>
      obtain ⟨ys,rfl,state⟩ := h
      exact state.same_slots (by simpa [same,Bool.and_comm] using stable)
    | cont d =>
      cases d with
      | zero =>
        obtain ⟨ys,eq,state⟩ := h
        cases eq
        exact state
      | succ => contradiction
    | _ => contradiction
  | @leave c s t x _ stop l =>
    obtain ⟨rfl,_,first,_⟩ := round ok
    have h := l first live
    cases x with
    | brk d => cases d <;> exact h
    | cont d => cases d with
      | zero => contradiction
      | succ => exact h
    | next => contradiction
    | _ => exact h

theorem drained {p : Plan} (ok : check p [] xs = some none) (live : Owns xs s)
    (run : Walk p s t x) : x = .cut ∨ x = .ret () ∧ ∀ i, t i = none := by
  have out := walk_safe run ok live
  cases x with
  | cut => exact .inl rfl
  | ret => exact .inr ⟨rfl,fun i => (out i).2 (by simp)⟩
  | _ => simp [Exit,At] at out

end Makoto.S1.Linear
