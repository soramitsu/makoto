import DataCallGuardPreserve

/-! An ordinary call suspends its caller. Track the caller through arbitrary
    nested steps until its frame is restored. The guard depends only on two
    slots outside the argument and result writes. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Suspension
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Outside (l : Nat) (back : Targets) (dst : Option Nat) : Prop :=
  l ∉ dst.toList ∧ ∀ q, some q ∈ back.map Prod.snd → l ≠ q.localId

/-- The caller is waiting immediately below this activation or deeper down.
    The depth counts the frames below the caller, excluding the caller itself. -/
inductive Waiting (i j depth : Nat) : Targets → Option Nat → List Act → Prop where
  | first {back : Targets} {dst : Option Nat} {up : Act} {more : List Act}
      (floor : more.length = depth) (active : Distinct up.store i j)
      (left : Outside i back dst) (right : Outside j back dst) :
      Waiting i j depth back dst (up :: more)
  | nested {back : Targets} {dst : Option Nat} {up : Act} {more : List Act}
      (below : Waiting i j depth up.back up.dst more) :
      Waiting i j depth back dst (up :: more)

def Pending (i j depth : Nat) (s : State) : Prop :=
  Waiting i j depth s.live.back s.live.dst s.saved

def Landing (i j depth : Nat) (s : State) : Prop :=
  Pending i j depth s ∨ (s.saved.length = depth ∧ Distinct s.live.store i j)

variable {p : Program} {s t : State} {d : Change} {i j k depth n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {u : Store} {v : Value} {b : Budget} {f : Func} {c z : Config Window}

theorem start (active : Distinct s.live.store i j)
    (left : i ∉ dst.toList ++ xs.flatMap claimed)
    (right : j ∉ dst.toList ++ xs.flatMap claimed)
    (ok : call p s dst k xs gs = .ok d) : Pending i j s.saved.length d.data := by
  simp only [List.mem_append,not_or] at left right
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,_,given,_,_,_,_,rfl⟩ := ok
  obtain ⟨x,y,hx,hy,live⟩ := active
  refine .first rfl ⟨x,y,((Calls.lent given).1 _ left.2).2.trans hx,
    ((Calls.lent given).1 _ right.2).2.trans hy,live⟩ ?_ ?_
  · exact ⟨left.1,fun _ hit eq => left.2 (eq.symm ▸ targetRoots given hit)⟩
  · exact ⟨right.1,fun _ hit eq => right.2 (eq.symm ▸ targetRoots given hit)⟩

theorem deeper {back : Targets} {more : List Act} (h : Waiting i j depth back dst more) :
    depth < more.length := by
  induction h with
  | first floor _ _ _ => simp [floor]
  | nested _ ih => simp; omega

theorem answered (h : Pending i j depth s) (ok : answer p s u v = .ok d) :
    Landing i j depth d.data := by
  unfold Pending at h
  cases below : s.saved with
  | nil => rw [below] at h; cases h
  | cons up more =>
    rw [below] at h
    simp only [answer,below,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
    obtain ⟨_,_,_,_,got,_,_,w,put,rfl⟩ := ok
    simp only [resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
    obtain ⟨_,restoreOk,write⟩ := put
    have same (l : Nat) (free : Outside l s.live.back s.live.dst) : Same l up.store w :=
      (restoredAt (fun q hit => free.2 q (by rwa [← collectedAt got])) restoreOk).trans
        (resultAt free.1 write)
    cases h with
    | nested prior => exact .inl prior
    | first floor active left right =>
      obtain ⟨x,y,hx,hy,live⟩ := active
      exact .inr ⟨floor,x,y,(same _ left).2.trans hx,(same _ right).2.trans hy,live⟩

theorem performed (h : Pending i j depth s) (ok : perform p s a = .ok d) :
    Landing i j depth d.data := by
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨g,_,_,quiet,ok⟩ := ok
  split at ok
  · simp only [reach,bindOk,mustOk] at ok
    obtain ⟨_,_,ok⟩ := ok
    split at ok
    · simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done,rfl⟩ := ok
      simp only [answer,bindOk,mustOk,reqOk,pureOk,Prod.exists] at done
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := done
      exact .inl h
    split at ok
    · unfold Calls.emit at ok
      split at ok <;> try contradiction
      cases ok
      exact .inl h
    split at ok
    · simp only [receive,bindOk,mustOk,pureOk] at ok
      obtain ⟨_,_,rfl⟩ := ok
      exact .inl h
    simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
    exact .inl (.nested h)
  · rename_i arg
    cases arg with
    | none => exact answered h ok
    | some _ =>
      simp only [bindOk,mustOk,Prod.exists] at ok
      obtain ⟨_,_,_,ran⟩ := ok
      exact answered h ran
  · simp only [bindOk,pureOk] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inl h

theorem effect {spine : Spine Window} (h : Pending i j depth s)
    (ok : effectAt machine engine p f s spine = .ok d) : Landing i j depth d.data := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact performed h ok
    · cases ok; exact .inl h
  · simp only [engine,Calls.branch,bindOk,reqOk,pureOk] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    exact .inl h
  · cases ok; exact .inl h

/-- Every prefix either keeps the suspended caller pending or contains a
    return to its original depth with the compared values still distinct. -/
theorem along (h : Pending i j depth s)
    (path : Live machine engine p f b n c s z t) :
    Pending i j depth t ∨ ∃ r y a, r ≤ n ∧ Live machine engine p f b r c s y a ∧
      a.saved.length = depth ∧ Distinct a.live.store i j ∧
      Live machine engine p f b (n-r) y a z t := by
  induction path with
  | here => exact .inl h
  | @more n c z s t d go next ih =>
    rcases effect h go.1 with pending | ⟨floor,active⟩
    · rcases ih pending with later | ⟨r,y,a,le,first,home,distinct,rest⟩
      · exact .inl later
      · exact .inr ⟨r+1,y,a,Nat.succ_le_succ le,.more go first,home,distinct,by simpa using rest⟩
    · exact .inr ⟨1,_,_,by omega,.more go (.here _ _),floor,active,by simpa using next⟩

theorem returned (active : Distinct s.live.store i j)
    (left : i ∉ dst.toList ++ xs.flatMap claimed)
    (right : j ∉ dst.toList ++ xs.flatMap claimed)
    (ok : call p s dst k xs gs = .ok d)
    (path : Live machine engine p f b n c d.data z t) (back : t.saved.length ≤ s.saved.length) :
    ∃ r y a, r ≤ n ∧ Live machine engine p f b r c d.data y a ∧ a.saved.length = s.saved.length ∧
      Distinct a.live.store i j ∧ Live machine engine p f b (n-r) y a z t := by
  exact (along (start active left right ok) path).resolve_left
    fun h => Nat.not_lt_of_ge back (deeper h)

/-- At the first return to the original depth the callee may have made
    arbitrarily many nested calls. No callee store invariant is needed. -/
theorem firstReturn (active : Distinct s.live.store i j)
    (left : i ∉ dst.toList ++ xs.flatMap claimed)
    (right : j ∉ dst.toList ++ xs.flatMap claimed)
    (ok : call p s dst k xs gs = .ok d)
    (path : Live machine engine p f b n c d.data z t) (back : t.saved.length = s.saved.length)
    (first : ∀ r y a, r < n → Live machine engine p f b r c d.data y a →
      a.saved.length ≠ s.saved.length) : Distinct t.live.store i j := by
  obtain ⟨r,y,a,le,prior,home,distinct,rest⟩ := returned active left right ok path (by omega)
  have ge : ¬r < n := fun lt => first _ _ _ lt prior home
  have eq : r = n := by omega
  rw [eq,Nat.sub_self] at rest
  cases rest
  exact distinct

#print axioms firstReturn
#print axioms start
#print axioms answered
#print axioms performed
#print axioms effect
#print axioms along
#print axioms returned
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Suspension
