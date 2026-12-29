import ValidatorBridgePlace

/-! Read and write destinations checked using the validator's hole
    queries. Keep the existing Raw typing and store invariant, replacing
    the check for a dropped part on the path or below it. -/
namespace Makoto.S1.ValidatorBridge.Paths
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 2500000

def ready (st : St) (q : Place) : Bool :=
  st.isWhole q.localId && st.holes.all (fun h => decide (relation h.1 q = .disjoint))

def reaches (st : St) (q : Place) : Bool :=
  st.isWhole q.localId && st.holes.all (fun h =>
    !(decide (h.1.proj.length < q.proj.length) && mayContain h.1 q))

variable {q r : Place} {st : St} {s : Store} {v x : Value} {pi : List Nat}
  {p : Schema.Program} {f : Func} {ty : Ty}

theorem available (ok : ready st q = true) : reaches st q = true := by
  simp only [ready,reaches,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok ⊢
  refine ⟨ok.1,fun h member => ?_⟩
  by_cases root : h.1.localId = q.localId
  · simp [(excludes (ok.2 _ member) root).1]
  simp [mayContain,root]

private theorem zipLonger {a b : List Proj} (c : List Proj) (short : a.length ≤ b.length) :
    a.zip (b ++ c) = a.zip b := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp at short
    | cons y ys => simp [ih (show xs.length ≤ ys.length by simpa using short)]

/-- A proper ancestor cannot be a hole. A check of a path through
    differently named indices must still see that ancestor. -/
theorem ancestors (model : Models p f st s)
    (slot : s.locals[q.localId]? = some v) (allowed : reaches st q = true)
    {a b : List Proj} (split : q.proj = a ++ b) (more : b ≠ [])
    (actual : Walk s q.localId [] v a pi x) : x.kind ≠ .hole := by
  intro gap
  simp only [reaches,Bool.and_eq_true,List.all_eq_true] at allowed
  obtain ⟨h,member,root,rho,y,walk,le⟩ :=
    model.full _ _ _ _ allowed.1 slot (reads actual) gap
  obtain ⟨short,_,same⟩ := common walk actual le
  have proper : h.1.proj.length < q.proj.length := by
    rw [split,List.length_append]
    have := List.length_pos_iff.mpr more
    omega
  have diff : different h.1.proj q.proj = false := by
    unfold different
    rw [split,zipLonger b short]
    exact same
  have hit : mayContain h.1 q = true := by simp [mayContain,root,Nat.le_of_lt proper,diff]
  have := allowed.2 _ member
  simp [hit,proper] at this

/-- Index and tag evidence are the existing ones. The hole component is
    furnished by the length and projection checks on strict ancestors. -/
theorem knownPath (model : Models p f st s) (slot : s.locals[q.localId]? = some v)
    (allowed : reaches st q = true) (one : solo q.proj = true) :
    Known s q.localId (st.proves q.localId) [] [] v q.proj := by
  constructor
  · intro a b path y split more walk
    exact ancestors model slot allowed split more walk
  · intro a b d n path y eq found go isRow len
    simp only [St.proves,List.nil_append,List.contains_iff_mem] at found
    have front : solo a = true := by
      rw [eq,singleAppend,Bool.and_eq_true] at one
      exact one.1
    obtain ⟨i,val,ticket,lt⟩ := recalled model found slot go front isRow len
    exact ⟨i,val,by simpa using ticket,lt⟩
  · intro a b k path y eq found go
    simp only [St.proves,List.nil_append,List.contains_iff_mem] at found
    obtain ⟨v',rho,z,here,walk,tag⟩ := model.fact _ k found
    have here : s.locals[q.localId]? = some v' := here
    rw [slot] at here
    cases here
    have front : solo a = true := by
      rw [eq,singleAppend,Bool.and_eq_true] at one
      exact one.1
    rw [(sameWalk go walk front).2]
    exact tag

theorem destination (model : Models p f st s) (types : Static.place p f st q = some ty)
    (allowed : reaches st q = true) :
    ∃ v d pi x, s.locals[q.localId]? = some v ∧ f.locals[q.localId]? = some d ∧
      Walk s q.localId [] v q.proj pi x ∧ locate s q = some (v,pi,x) ∧ Has p true ty x ∧
      ∀ new w, Has p true ty new → patch pi v new = some w → Has p true d.ty w := by
  simp only [Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
  obtain ⟨d,decl,types⟩ := types
  have lt : q.localId < s.locals.length := by
    rw [model.size]
    exact (List.getElem?_eq_some_iff.mp decl).choose
  have slot := List.getElem?_eq_getElem lt
  have typed := model.typed _ _ d slot decl
  have one := (followShape types).2
  obtain ⟨pi,x,walk⟩ := finds types typed (knownPath model slot allowed one)
  obtain ⟨good,back⟩ := lands walk typed types
  refine ⟨_,d,pi,x,slot,decl,walk,?_,good,back⟩
  simp [locate,slot,resolves walk one,reads walk]

/-- Every descendant of a readable place is complete. This applies
    separately to each element walked by a range. -/
theorem intact (model : Models p f st s) (allowed : ready st q = true)
    (slot : s.locals[q.localId]? = some v) (go : Walk s q.localId [] v q.proj pi x) :
    x.live = true := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at allowed
  apply solid
  intro sigma y seen gap
  have all : get (pi ++ sigma) v = some y := by rw [getAppend,reads go]; exact seen
  obtain ⟨h,member,root,rho,z,walk,le⟩ := model.full _ _ _ _ allowed.1 slot all gap
  obtain ⟨left,right⟩ := separated (allowed.2 h member) root walk go
  exact (List.prefix_or_prefix_of_prefix le (List.prefix_append pi sigma)).elim left right

/-- The Raw load succeeds with a fully initialized value of the checked
    type. There is no premise about lookup or execution succeeding. -/
theorem loaded (model : Models p f st s) (types : Static.place p f st q = some ty)
    (allowed : ready st q = true) : ∃ x, load s q = some x ∧ Has p false ty x := by
  obtain ⟨v,d,path,x,slot,_,walk,found,good,_⟩ := destination model types (available allowed)
  have live := intact model allowed slot walk
  exact ⟨x,by simp [load,found,live,guard],complete good live⟩

#print axioms ancestors
#print axioms destination
#print axioms intact
#print axioms loaded
end Makoto.S1.ValidatorBridge.Paths
