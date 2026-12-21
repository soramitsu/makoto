import DispatchReach
import ForestPosts
import DispatchDecode

/-! Test each call after declining earlier allocations. Unmodified and
written guard roots can both carry the requested constant bytes. The
loop body is tested at the maximum index permitted by its own cut. -/
namespace Makoto.S1.Dispatch
open Projection
open Forest (Cursor Piece)
open Cross (Vars Facts)

variable {q : Shape} {s : Cursor} {i k d n : Nat} {c : Code} {a : Cut}
  {active : List Nat} {hs : Facts} {vs : Vars} {p : Piece}

theorem entry_bound (eq : a.ns = q.sizes) (bound : q.Bounded)
    (pre : Flexible q active a.s i k hs)
    (good : ∀ τ, Holds τ (hs ++ a.init) → (Cross.less a.s.base a.cap).eval τ 0) :
    seed a.second q.l q.m ≤ a.cap := by
  obtain ⟨_,access⟩ := pre.one
  obtain ⟨τ,lay,inputs,_,_,ready⟩ :=
    access [Multi.scalar (seed a.second q.l q.m)]
  have val : τ.ints a.s.base = ↑(seed a.second q.l q.m) := (Multi.fills_cons.mp lay).1.1
  have proof := good _ (holds_append.mpr
    ⟨ready _ (Nat.le_refl _),a.init_ok eq bound inputs val _⟩)
  change τ.ints a.s.base ≤ ↑a.cap at proof
  rwa [val,Int.ofNat_le] at proof

theorem Code.necessary (bound : q.Bounded) (ord : c.Bounded q.sizes.length)
    (good : Valid ((c.gen q.sizes i d s).emit vs hs))
    (free : c.independent active = true) (pre : Flexible q active s i k hs) :
    c.Accept q k := by
  induction c generalizing i k d s vs hs active with
  | done => trivial
  | call g more ih =>
    obtain ⟨check,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨_,access⟩ := pre.one
    obtain ⟨τ,lay,inputs,idx,roots,ready⟩ := access (g.probe k)
    exact ⟨Forest.rows_necessary ord.1 check (ready _ (Nat.le_refl _)) idx inputs.x roots.lengths lay,
      ih ord.2 rest free (pre.after fun _ => single_skip ord.1)⟩
  | loop flag v body more left right =>
    let a : Cut := ⟨q.sizes,cuts q.sizes.length body,s,flag,v,d⟩
    let part := body.gen q.sizes (a.r+3) (d+1) a.inside
    obtain ⟨block,rest⟩ := ArrayCall.valid_append.mp good
    change Valid ((a.block part).emit vs hs) at block
    simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at block
    obtain ⟨⟨enter,_⟩,inside⟩ := block
    rw [independent,Bool.and_eq_true] at free
    refine ⟨entry_bound (a := a) rfl bound pre enter,?_,?_⟩
    · intro pos
      exact left ord.2.1 inside free.1 (pre.body (a := a) body rfl rfl bound (n := v-1)
        (by change v-1 < v; omega) ord.1)
    · apply right ord.2.2 rest free.2
      apply pre.after (p := a.block part)
      intro f
      refine ⟨a.values q f 0,a.width,?_⟩
      intro τ u _ inputs _ roots lay
      have h := a.model rfl bound (Nat.zero_le _) ord.1 inputs (fun j lt _ => roots j lt) lay u
      exact ⟨h.1,h.2.1⟩
  | branch r o t y z more left right next =>
    obtain ⟨root,_,lo,hi,byes,bno,bmore⟩ := ord
    simp only [independent,Bool.and_eq_true,Bool.not_eq_true'] at free
    obtain ⟨⟨⟨fresh,fy⟩,fz⟩,fm⟩ := free
    have fr : r ∉ active := by simpa using fresh
    rw [gen] at good
    obtain ⟨checks,fork⟩ := ArrayCall.valid_append.mp good
    obtain ⟨arms,rest⟩ := ArrayCall.valid_append.mp fork
    obtain ⟨yes,no⟩ := ArrayCall.valid_append.mp arms
    have fit := guard_bound pre root checks
    have yesOk := left byes yes fy (pre.arm bound fr root lo hi fit true rfl rfl)
    have noOk := right bno no fz (pre.arm bound fr root lo hi fit false rfl rfl)
    refine ⟨fit,yesOk,noOk,next bmore rest fm ?_⟩
    let read := load s i r o
    let p := y.gen q.sizes i d read.next.enter
    let h := z.gen q.sizes i (d+y.loops) {p.next with root := s.root, base := read.next.base+1}
    let w := z.gen q.sizes i (d+y.loops) {p.next with root := s.root}
    let fork := read.next.join (s.base+2) t (Forest.modified q.sizes.length p.next w.next) p h w
    have arrive := pre.after (p := read.seq fork) fun _ =>
      fork_skip bound root lo hi fit (Code.skip bound byes yesOk) (Code.skip bound bno noOk)
    rw [Piece.seq,← List.append_assoc] at arrive
    exact arrive

theorem Shape.exit_iff (bound : q.Bounded) (safe : q.Safe) : Valid q.exit ↔ q.PostsOK := by
  let f : Forest.Shape := ⟨q.sizes,.straight q.l,.done,q.posts⟩
  apply Forest.posts_iff (q := f) (site := q.piece.next.site) (hs := q.entry ++ q.piece.facts)
    (rs := q.piece.next.root) (vs := inputs q.sizes.length ++ q.piece.vars)
    (Shape.post_roots bound)
  · obtain ⟨_,access⟩ := ((first_reach bound).after (p := q.piece)
      (fun _ => Code.skip bound bound.2.2.2.1 safe)).one
    obtain ⟨τ,_,_,_,_,ready⟩ := access []
    exact ⟨_,ready _ (Nat.le_refl _)⟩
  · intro τ h
    obtain ⟨entry,after⟩ := holds_append.mp h
    apply Code.lengths _ after
    intro j hj
    simpa only [Nat.zero_add] using ((entry_iff.mp entry).1 j hj).1

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) (posts : q.PostsOK) :
    Valid q.goals :=
  ArrayCall.valid_append.mpr ⟨ArrayCall.valid_append.mpr
    ⟨Chain.helper_valid,Code.sufficient bound.1 bound.2.2.2.1 (first_ready safe)⟩,
    (Shape.exit_iff bound safe).mpr posts⟩

theorem Shape.iff_safe (bound : q.Bounded) (free : q.code.independent [] = true) :
    Valid q.goals ↔ q.Safe ∧ q.PostsOK := by
  constructor
  · intro valid
    rw [goals,ArrayCall.valid_append,ArrayCall.valid_append] at valid
    obtain ⟨⟨_,good⟩,posts⟩ := valid
    have safe := Code.necessary bound bound.2.2.2.1 good free (first_reach bound)
    exact ⟨safe,(Shape.exit_iff bound safe).mp posts⟩
  exact fun ⟨safe,posts⟩ => Shape.sufficient bound safe posts

end Makoto.S1.Dispatch
