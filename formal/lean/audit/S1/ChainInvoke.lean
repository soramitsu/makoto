import ChainRestore
import ChainBody

/-! The box is moved out of the caller, then consumed inside put. Both
mutable results come from that same execution and the shared result is
unchanged. No caller slot outside the two roots and box is changed. -/
namespace Makoto.S1.Chain
open Loans

variable {s : Frame} {g : Call} {a : Roots} {sizes : Nat → Nat} {k dst limit : Nat}
  {x : Int} {v : Value}

private theorem writeback_state (base : State sizes s a) (ord : g.Ordered)
    (hit : (a g.b)[k]? = some v) :
    State sizes (writeback g s a k v x) (g.changed a k x true) := by
  obtain ⟨la,lb,lc,_,ac,_⟩ := ord
  have found := List.mem_of_getElem? hit
  have all (j : Nat) (lt : j < 3) :
      let ys := g.changed a k x true j
      writeback g s a k v x j = some (.array ys) ∧ ys.length = sizes j ∧
        (∀ y ∈ ys, y.allowed .read = true) ∧ (∀ y ∈ ys, y.allowed .copy = true) := by
    by_cases left : j = g.a
    · subst j
      simp only [Call.changed,if_true,hit,Option.getD_some,writeback,setSlot,if_neg ac]
      exact ⟨trivial,(List.length_set ..).trans (base.size _ la),
        allowed_set (base.live _ la) (base.live _ lb _ found),
        allowed_set (base.copyable _ la) (base.copyable _ lb _ found)⟩
    by_cases right : j = g.c
    · subst j
      simp only [Call.changed,if_true,if_neg left,writeback,setSlot]
      exact ⟨trivial,(List.length_set ..).trans (base.size _ lc),
        allowed_set (base.live _ lc) rfl,allowed_set (base.copyable _ lc) rfl⟩
    simp only [Call.changed,if_true,if_neg left,if_neg right,writeback,setSlot]
    exact ⟨base.root _ lt,base.size _ lt,base.live _ lt,base.copyable _ lt⟩
  exact ⟨fun j lt => (all j lt).1,fun j lt => (all j lt).2.1,
    fun j lt => (all j lt).2.2.1,fun j lt => (all j lt).2.2.2⟩

theorem invoke_ok (base : State sizes s a) (checked : Checked g s dst k)
    (box : s (dst+1) = some (.box (.num .u8 x))) (far : 4 < dst)
    (ord : g.Ordered) (fit : g.Fits sizes limit) (inside : k < limit) :
    ∃ t entry out, invoke (g.plan dst) s = some t ∧
      Mixed.prepare s (g.plan dst) = some (Mixed.caller s (g.plan dst),entry) ∧
      put entry = some out ∧ Mixed.finish (g.plan dst) (Mixed.caller s (g.plan dst)) out .unit =
        some t ∧ entry 3 = some (.box (.num .u8 x)) ∧ out 3 = none ∧ out 1 = entry 1 ∧
      State sizes t (g.changed a k x true) ∧
      (∀ j, 2 < j → j ≠ dst+1 → t j = s j) ∧ t (dst+1) = none := by
  obtain ⟨e,prep,p,q,r,b⟩ := prepare_ok base checked box far ord fit inside
  have ⟨la,lb,lc,_⟩ := ord
  have ⟨⟨al,ah⟩,⟨bl,bh⟩,⟨cl,ch⟩⟩ := fit
  have upper : g.hiB ≤ (a g.b).length := by rwa [base.size _ lb]
  have bounded : k < (a g.b).length := by omega
  have hit := List.getElem?_eq_getElem bounded
  have found := List.getElem_mem bounded
  obtain ⟨out,ran,resA,same,resC,gone⟩ := put_ok p q r b (part_live (base.live _ la))
    (part_live (base.live _ lb)) (part_live (base.live _ lc))
    (part_size (by omega) (by rwa [base.size _ la]))
    (part_size (by omega) (by rwa [base.size _ lc]))
    (part_first (by omega) upper) (base.copyable _ lb _ found)
  have caller := saved_state base far g
  have back := finish_ok caller (saved_ranges checked) ord fit inside resA resC
    (base.live _ lb _ found)
  refine ⟨_,e,out,?_,prep,ran,back,b,gone,same.trans q.symm,
    writeback_state caller ord hit,?_,?_⟩
  · simp [invoke,prep,ran,back]
  · intro j gt off
    rw [writeback,slot_frame _ _ (by omega),slot_frame _ _ (by omega),
      saved,if_neg (Ne.symm off)]
  · rw [writeback,slot_frame _ _ (by omega),slot_frame _ _ (by omega),saved,if_pos rfl]

end Makoto.S1.Chain
