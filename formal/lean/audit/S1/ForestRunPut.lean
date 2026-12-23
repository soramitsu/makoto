import ForestRunBorrow
import ChainRestore

/-! The ordinary put helper consumes its box. Its two mutable slice
results are spliced back at independent lower bounds. The shared input
may supply a byte at an entirely different offset. -/
namespace Makoto.S1.Forest
open Chain (Ends spanOf)
open Loans

variable {s out : Frame} {ns : List Nat} {a : Roots} {g : Call} {b : Arg}
  {dst k slot n : Nat} {layout : Layout} {x : Int} {v : Value}

def Call.changed (g : Call) (k : Nat) (x : Int) (a : Roots) : Roots :=
  fun r => if r = g.a.root then
      (a r).set (k+g.a.lo) ((a g.b.root)[k+g.b.lo]?.getD .unit)
    else if r = g.c.root then (a r).set (k+g.c.lo) (.num .u8 x) else a r

def Call.back (g : Call) (s : Frame) (a : Roots) (k : Nat) (v : Value) (x : Int) : Frame :=
  setSlot (setSlot s g.a.root (some (.array ((a g.a.root).set (k+g.a.lo) v)))) g.c.root
    (some (.array ((a g.c.root).set (k+g.c.lo) (.num .u8 x))))

private theorem restore_one {xs : List Value} (root : s b.root = some (.array xs))
    (ends : Ends s slot (k+b.lo) (k+b.hi)) (inside : b.lo < b.hi)
    (hi : k+b.hi ≤ xs.length)
    (ret : out n = some (.array ((Chain.part xs (k+b.lo) (k+b.hi)).set 0 v))) :
    restore out [Window.slice b.root n (spanOf slot (k+b.lo) (k+b.hi)) true] s =
      some (setSlot s b.root (some (.array (xs.set (k+b.lo) v)))) := by
  let u := spanOf slot (k+b.lo) (k+b.hi)
  have lt : u.lo < u.hi := Nat.add_lt_add_left inside k
  have good : u.Valid s b.root xs.length (u.slice xs) :=
    ⟨index_ne_array root ends.1,index_ne_array root ends.2,ends.1,ends.2,Nat.le_of_lt lt,hi,
     Range.slice_length (Nat.le_of_lt lt) hi⟩
  have valid : u.Valid s b.root xs.length ((u.slice xs).set 0 v) :=
    { good with size := by simp [good.size] }
  have done := Window.restore_slice (asSlice := true) root valid ret
  rw [Range.put_first good lt] at done
  exact done

theorem finish_ok (base : State ns s a) (ok : Checked g s dst k layout)
    (ord : g.Bounded ns.length) (fit : g.Fits ns k)
    (retA : out 0 = some (.array ((g.a.view a k).set 0 v)))
    (retC : out 2 = some (.array ((g.c.view a k).set 0 (.num .u8 x))))
    (live : v.allowed .read = true) :
    Mixed.finish (g.arranged dst layout) s out .unit = some (g.back s a k v x) := by
  obtain ⟨la,_,lc,_,ac,_⟩ := ord
  have liveA := allowed_all_iff.mpr (Chain.allowed_set (k := 0)
    (allowed_all_iff.mp (Arg.view_live la base k)) live)
  have liveC := allowed_all_iff.mpr (Chain.allowed_set (k := 0) (v := .num .u8 x)
    (allowed_all_iff.mp (Arg.view_live lc base k)) rfl)
  have available : Mixed.returned (g.arranged dst layout) out = true := by
    simp [Mixed.returned,Call.arranged,readSlot,retA,retC,Value.allowed,liveA,liveC,guard]
  have p := base.root _ la.1
  have r := base.root _ lc.1
  have first := restore_one (b := g.a) p ok.first fit.1.1
    (by rw [base.len _ la.1]; exact fit.1.2) retA
  let tail := (g.arranged dst layout).loans.drop 1
  have back : restore out (g.arranged dst layout).loans s = some (g.back s a k v x) :=
    (restore_append tail first).trans
      (restore_one (b := g.c) ((slot_frame s _ ac.symm).trans r)
        ⟨index_preserved (index_ne_array p ok.third.1) ok.third.1 _,
         index_preserved (index_ne_array p ok.third.2) ok.third.2 _⟩ fit.2.2.1
        (by rw [base.len _ lc.1]; exact fit.2.2.2) retC)
  simp only [Mixed.finish,available,back]
  rfl

private theorem back_ok (base : State ns s a) (ord : g.Bounded ns.length)
    (hit : (a g.b.root)[k+g.b.lo]? = some v) (small : Ty.u8.Fits x) :
    State ns (g.back s a k v x) (g.changed k x a) := by
  obtain ⟨la,lb,lc,_,ac,_⟩ := ord
  have found := base.typed _ lb.1 _ (List.mem_of_getElem? hit)
  have each (j : Nat) (lt : j < ns.length) :
      let ys := g.changed k x a j
      g.back s a k v x j = some (.array ys) ∧ ys.length = size ns j ∧ Bytes ys := by
    by_cases left : j = g.a.root
    · subst j
      simp only [Call.changed,if_true,hit,Option.getD_some,Call.back,setSlot,if_neg ac]
      exact ⟨trivial,(List.length_set ..).trans (base.len _ la.1),(base.typed _ la.1).set _ found⟩
    by_cases right : j = g.c.root
    · subst j
      simp only [Call.changed,if_true,if_neg left,Call.back,setSlot]
      exact ⟨trivial,(List.length_set ..).trans (base.len _ lc.1),
        (base.typed _ lc.1).set _ ⟨x,rfl,small⟩⟩
    simp only [Call.changed,if_neg left,if_neg right,Call.back,setSlot]
    exact ⟨base.root _ lt,base.len _ lt,base.typed _ lt⟩
  exact ⟨fun j lt => (each j lt).1,fun j lt => (each j lt).2.1,fun j lt => (each j lt).2.2⟩

theorem invoke_at (base : State ns s a) (checked : Checked g s dst k layout)
    (box : s (dst+1) = some (.box (.num .u8 x))) (far : ns.length ≤ dst)
    (ord : g.Bounded ns.length) (fit : g.Fits ns k) (small : Ty.u8.Fits x) :
    ∃ t entry out, Chain.invoke (g.arranged dst layout) s = some t ∧
      Mixed.prepare s (g.arranged dst layout) = some (Mixed.caller s (g.arranged dst layout),entry) ∧
      Chain.put entry = some out ∧ Mixed.finish (g.arranged dst layout) (Mixed.caller s (g.arranged dst layout)) out .unit =
        some t ∧ entry 3 = some (.box (.num .u8 x)) ∧ out 3 = none ∧ out 1 = entry 1 ∧
      State ns t (g.changed k x a) ∧ (∀ j, ns.length ≤ j → j ≠ dst+1 → t j = s j) ∧
      t (dst+1) = none := by
  obtain ⟨e,prep,p,q,r,b⟩ := prepare_ok base checked box far ord fit
  have ⟨la,lb,lc,_⟩ := ord
  have upper : k+g.b.hi ≤ (a g.b.root).length := by rw [base.len _ lb.1]; exact fit.2.1.2
  have low := Nat.add_lt_add_left fit.2.1.1 k
  have bounded := Nat.lt_of_lt_of_le low upper
  have hit := List.getElem?_eq_getElem bounded
  have found := List.getElem_mem bounded
  obtain ⟨o,ran,resA,same,resC,gone⟩ := Chain.put_ok p q r b (Arg.view_live la base k)
    (Arg.view_live lb base k) (Arg.view_live lc base k) (Arg.view_size la base fit.1)
    (Arg.view_size lc base fit.2.2) (Chain.part_first low upper) ((base.typed _ lb.1).live .copy _ found)
  have caller := base.saved (layout := layout) far g
  have back := finish_ok caller checked.saved ord fit resA resC
    ((base.typed _ lb.1).live .read _ found)
  have ha := la.1
  have hc := lc.1
  refine ⟨_,e,o,?_,prep,ran,back,b,gone,same.trans q.symm,back_ok caller ord hit small,?_,?_⟩
  · simp [Chain.invoke,prep,ran,back]
  · intro j gt off
    rw [Call.back,slot_frame _ _ (by omega),slot_frame _ _ (by omega),saved,if_neg (Ne.symm off)]
  · rw [Call.back,slot_frame _ _ (by omega),slot_frame _ _ (by omega),saved,if_pos rfl]

theorem invoke_ok (base : State ns s a) (checked : Checked g s dst k)
    (box : s (dst+1) = some (.box (.num .u8 x))) (far : ns.length ≤ dst)
    (ord : g.Bounded ns.length) (fit : g.Fits ns k) (small : Ty.u8.Fits x) :
    ∃ t entry out, Chain.invoke (g.plan dst) s = some t ∧
      Mixed.prepare s (g.plan dst) = some (Mixed.caller s (g.plan dst),entry) ∧
      Chain.put entry = some out ∧ Mixed.finish (g.plan dst) (Mixed.caller s (g.plan dst)) out .unit =
        some t ∧ entry 3 = some (.box (.num .u8 x)) ∧ out 3 = none ∧ out 1 = entry 1 ∧
      State ns t (g.changed k x a) ∧ (∀ j, ns.length ≤ j → j ≠ dst+1 → t j = s j) ∧
      t (dst+1) = none :=
  by
    rw [show g.plan dst = g.arranged dst .padded from rfl]
    exact invoke_at base checked box far ord fit small

end Makoto.S1.Forest
