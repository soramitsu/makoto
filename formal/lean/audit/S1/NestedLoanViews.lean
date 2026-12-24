import NestedLoanWrites

/-! Relate recursive path selection and replacement to the actual Core
view zipper, including the conditions for replacing a subtree. -/
namespace Makoto.S1.Loans.Nested
open Regions

inductive Supported : List Proj → Prop
  | here : Supported []
  | field {i ps} : Supported ps → Supported (.field i :: ps)
  | index {slot ps} : Supported ps → Supported (.index slot :: ps)
  | range {a b} : Supported [.range a b]

variable {ps : List Proj} {s t : Frame} {p : Path} {l : Loan} {ls : List Loan}
  {v w : View} {x y u : Value} {i : Nat} {xs : List Value} {k : Node}

private theorem windowSeen {l h : Nat} {f : List Value → Value}
    (seen : window v xs f l h = some w) :
    l ≤ h ∧ h ≤ xs.length ∧ w.value = .array ((xs.drop l).take (h-l)) := by
  simp [window,guard] at seen
  obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp seen
  split at test <;> try contradiction
  cases eq
  rename_i bounds
  exact ⟨bounds.1,bounds.2,rfl⟩

theorem Supported.resolve (form : Supported ps) (seen : descend s v ps = some w) :
    ∃ p, Linked s ps p ∧ At p v.value w.value := by
  induction form generalizing v with
  | here => cases seen; exact ⟨_,.here,.here⟩
  | @field i _ _ ih =>
    cases src : v.value <;> simp only [descend,src] at seen <;> try contradiction
    rename_i id xs
    obtain ⟨child,found,rest⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨p,linked,sub⟩ := ih rest
    exact ⟨_,.field (id := id) linked,.child found sub⟩
  | index _ ih =>
    rw [descend] at seen
    obtain ⟨j,idx,tail⟩ := Option.bind_eq_some_iff.mp seen
    cases src : v.value <;> rw [src] at tail <;> try contradiction
    all_goals
      obtain ⟨child,found,rest⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨p,linked,sub⟩ := ih rest
    · exact ⟨_,.index (cap := none) idx linked,.child found sub⟩
    · rename_i cap
      exact ⟨_,.index (cap := some cap) idx linked,.child found sub⟩
  | range =>
    rw [descend] at seen
    obtain ⟨a,lo,tail⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨b,hi,last⟩ := Option.bind_eq_some_iff.mp tail
    cases src : v.value <;> rw [src] at last <;> try contradiction
    all_goals
      obtain ⟨ord,bound,eq⟩ := windowSeen last
      rw [eq]
    · exact ⟨_,.range (cap := none) lo hi,.window ord bound⟩
    · rename_i cap
      exact ⟨_,.range (cap := some cap) lo hi,.window ord bound⟩

private theorem step {field : Proj} {q : Path}
    (h : ∀ v : View, ∀ x, At q v.value x → ∃ w,
      descend s v ps = some w ∧ w.value = x ∧
      ∀ y, q.Width y → w.replace y = v.replace (q.put v.value y))
    (go : ∀ xs : List Value, v.value = k.wrap xs → ∀ child, xs[i]? = some child →
      descend s v (field::ps) =
        descend s (v.child child (fun z => k.wrap (xs.set i z))) ps)
    (found : At (.child k i q) v.value x) :
    ∃ w, descend s v (field::ps) = some w ∧ w.value = x ∧
      ∀ y, (Path.child k i q).Width y →
        w.replace y = v.replace ((Path.child k i q).put v.value y) := by
  obtain ⟨xs,eq,r,seen,sub⟩ := found.extractChild
  obtain ⟨w,down,leaf,rep⟩ := h (v.child r (fun z => k.wrap (xs.set i z))) _ sub
  refine ⟨w,(go xs eq r seen).trans down,leaf,?_⟩
  intro y ok
  rw [eq,child_put seen]
  exact rep y ok

theorem Linked.descends (linked : Linked s ps p) (found : At p v.value x) :
    ∃ w, descend s v ps = some w ∧ w.value = x ∧
      ∀ y, p.Width y → w.replace y = v.replace (p.put v.value y) := by
  induction linked generalizing v x with
  | here => cases found; exact ⟨v,rfl,rfl,fun _ _ => rfl⟩
  | field _ ih =>
    refine step (fun v x => ih (v := v) (x := x)) ?_ found
    intro xs eq r old
    simp [descend,eq,Node.wrap,old]
  | @index slot i c _ _ idx _ ih =>
    refine step (fun v x => ih (v := v) (x := x)) ?_ found
    intro xs eq r old
    cases c <;> simp [descend,idx,eq,Node.wrap,pack,old]
  | @range a b l h c lo hi =>
    obtain ⟨xs,eq,ord,bound,rfl⟩ := found.slice
    refine ⟨⟨.array ((xs.drop l).take (h-l)),fun z => do
      let .array ys := z | none
      guard (ys.length == h-l)
      v.replace (pack c (xs.take l ++ ys ++ xs.drop h))⟩,?_,rfl,?_⟩
    · cases c <;> simp [descend,lo,hi,eq,Node.wrap,pack,window,guard,ord,bound] <;>
        funext z <;> cases z <;> rfl
    · rintro _ ⟨ys,rfl,size⟩
      rw [eq,window_put]
      simp [guard,size,Node.wrap]

theorem Linked.align (linked : Linked s ps p)
    (fixed : ∀ q ∈ ps, match q with
      | .index n => S1.index t n = S1.index s n
      | .range a b => S1.index t a = S1.index s a ∧ S1.index t b = S1.index s b
      | _ => True) : Linked t ps p := by
  induction linked with
  | here => exact .here
  | field _ ih => exact .field (ih fun q h => fixed q (List.mem_cons_of_mem _ h))
  | @index slot i _ _ _ idx _ ih =>
    have eq : S1.index t slot = S1.index s slot := fixed _ List.mem_cons_self
    exact .index (eq.trans idx) (ih fun q h => fixed q (List.mem_cons_of_mem _ h))
  | @range a b _ _ _ lo hi =>
    have eq : S1.index t a = S1.index s a ∧ S1.index t b = S1.index s b := fixed _ List.mem_cons_self
    exact .range (eq.1.trans lo) (eq.2.trans hi)

/-- Slot equality need only hold for the protected index locals. -/
theorem Linked.stable (stable : Loans.stable ls = true) (mem : l ∈ ls)
    (fixed : ∀ j, protectedSlot ls j → t j = s j) (linked : Linked s l.place.path p) :
    Linked t l.place.path p := by
  have path := List.all_eq_true.mp stable _ mem
  have unchanged (n : Nat)
      (ok : ls.all (fun g => !g.exclusive || n != g.place.root) = true) :
      S1.index t n = S1.index s n := by
    have safe : protectedSlot ls n := by
      intro g hg ex
      simpa [ex] using List.all_eq_true.mp ok g hg
    simp [S1.index,fixed n safe]
  apply linked.align
  intro q member
  have check := List.all_eq_true.mp path q member
  cases q with
  | index n => exact unchanged n check
  | range a b =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨unchanged a lo,unchanged b hi⟩
  | _ => trivial

end Makoto.S1.Loans.Nested
