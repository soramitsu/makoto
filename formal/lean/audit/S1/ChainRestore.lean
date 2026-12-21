import ChainBorrow

/-! Each mutable slice writes back its first element. Distinct mutable
roots make the restorations commute even with overlapping index intervals
and shared endpoint slots. Shared ranges never write to the caller. -/
namespace Makoto.S1.Chain
open Loans

variable {s out : Frame} {r t f j u w k h m : Nat} {xs ys : List Value} {v z : Value}

private theorem restore_one {a : Range}
    (root : s r = some (.array xs)) (left : index s a.start = some a.lo)
    (right : index s a.stop = some a.hi) (inside : a.lo < a.hi)
    (stop : a.hi ≤ xs.length) (result : out f = some (.array ((a.slice xs).set 0 v))) :
    restore out [Window.slice r f a true] s =
      some (setSlot s r (some (.array (xs.set a.lo v)))) := by
  have ok : a.Valid s r xs.length ((a.slice xs).set 0 v) :=
    ⟨index_ne_array root left,index_ne_array root right,left,right,Nat.le_of_lt inside,stop,
      by rw [List.length_set,Range.slice_length (Nat.le_of_lt inside) stop]⟩
  have eq : a.put xs ((a.slice xs).set 0 v) = xs.set a.lo v := by
    apply List.ext_getElem?
    intro i
    by_cases hit : a.contains i
    · rw [Range.inside ok hit]
      unfold Range.contains at hit
      by_cases same : i = a.lo
      · subst i
        simp [Range.slice_length ok.ordered stop,show 0 < a.hi-a.lo by omega,
          show a.lo < xs.length by omega]
      unfold Range.slice
      rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
        List.getElem?_take,if_pos (by omega),List.getElem?_drop,Nat.add_sub_of_le hit.1]
    rw [Range.outside ok hit,List.getElem?_set_ne (by unfold Range.contains at hit; omega)]
  have done := Window.restore_slice (asSlice := true) root ok result
  rw [eq] at done
  exact done

private theorem restore_ordered (b : Range) (slot formal : Nat)
    (distinct : r ≠ t) (p : s r = some (.array xs)) (q : s t = some (.array ys))
    (first : Ends s u k h) (second : Ends s w k m)
    (loA : k < h) (hiA : h ≤ xs.length) (loC : k < m) (hiC : m ≤ ys.length)
    (retA : out f = some (.array ((part xs k h).set 0 v)))
    (retC : out j = some (.array ((part ys k m).set 0 z))) :
    restore out [Window.slice r f (spanOf u k h) true,Window.slice slot formal b false,
      Window.slice t j (spanOf w k m) true] s =
      some (setSlot (setSlot s r (some (.array (xs.set k v)))) t
        (some (.array (ys.set k z)))) := by
  have a := restore_one (a := spanOf u k h) p first.1 first.2 loA hiA retA
  exact (restore_append [Window.slice slot formal b false,Window.slice t j (spanOf w k m) true]
    a).trans (restore_one (a := spanOf w k m) ((slot_frame s _ distinct.symm).trans q)
      (index_preserved (index_ne_array p second.1) second.1 _)
      (index_preserved (index_ne_array p second.2) second.2 _) loC hiC retC)

theorem restore_commutes (b : Range) (slot formal : Nat)
    (distinct : r ≠ t) (p : s r = some (.array xs)) (q : s t = some (.array ys))
    (first : Ends s u k h) (second : Ends s w k m)
    (loA : k < h) (hiA : h ≤ xs.length) (loC : k < m) (hiC : m ≤ ys.length)
    (retA : out f = some (.array ((part xs k h).set 0 v)))
    (retC : out j = some (.array ((part ys k m).set 0 z))) :
    restore out [Window.slice r f (spanOf u k h) true,Window.slice slot formal b false,
      Window.slice t j (spanOf w k m) true] s =
    restore out [Window.slice t j (spanOf w k m) true,Window.slice slot formal b false,
      Window.slice r f (spanOf u k h) true] s := by
  rw [restore_ordered _ _ _ distinct p q first second loA hiA loC hiC retA retC,
      restore_ordered _ _ _ distinct.symm q p second first loC hiC loA hiA retC retA]
  congr 1
  funext i
  by_cases eq : i = r
  · subst i
    simp [setSlot,distinct]
  simp [setSlot,eq]

theorem allowed_set {mode : Access} (live : ∀ y ∈ xs, y.allowed mode = true)
    (ok : v.allowed mode = true) : ∀ y ∈ xs.set k v, y.allowed mode = true := by
  intro y mem
  rcases List.mem_or_eq_of_mem_set mem with orig | rfl
  · exact live _ orig
  · exact ok

variable {g : Call} {dst limit : Nat} {a : Roots} {sizes : Nat → Nat} {x : Int}

def writeback (g : Call) (s : Frame) (a : Roots) (k : Nat) (v : Value) (x : Int) : Frame :=
  setSlot (setSlot s g.a (some (.array ((a g.a).set k v)))) g.c
    (some (.array ((a g.c).set k (.num .u8 x))))

theorem finish_ok (base : State sizes s a) (ok : Checked g s dst k)
    (ord : g.Ordered) (fit : g.Fits sizes limit) (inside : k < limit)
    (retA : out 0 = some (.array ((part (a g.a) k g.hiA).set 0 v)))
    (retC : out 2 = some (.array ((part (a g.c) k g.hiC).set 0 (.num .u8 x))))
    (live : v.allowed .read = true) :
    Mixed.finish (g.plan dst) s out .unit = some (writeback g s a k v x) := by
  obtain ⟨la,_,lc,_,ac,_⟩ := ord
  obtain ⟨⟨al,ah⟩,_,⟨cl,ch⟩⟩ := fit
  have liveA := allowed_all_iff.mpr (allowed_set (k := 0)
    (allowed_all_iff.mp (part_live (k := k) (h := g.hiA) (base.live _ la))) live)
  have liveC := allowed_all_iff.mpr (allowed_set (k := 0) (v := .num .u8 x)
    (allowed_all_iff.mp (part_live (k := k) (h := g.hiC) (base.live _ lc))) rfl)
  have available : Mixed.returned (g.plan dst) out = true := by
    simp [Mixed.returned,Call.plan,readSlot,retA,retC,Value.allowed,liveA,liveC,guard]
  have back : restore out (g.plan dst).loans s = some (writeback g s a k v x) :=
    restore_ordered (spanOf (dst+4) k g.hiB) g.b 1 ac (base.root _ la) (base.root _ lc)
      ok.left ok.right (by omega) (by rwa [base.size _ la])
      (by omega) (by rwa [base.size _ lc]) retA retC
  simp only [Mixed.finish,available,back]
  rfl

end Makoto.S1.Chain
