import SignedTreeRows
import SignedTreeDivision

/-! The row for an operation depends only on preceding assignments.
In the reverse direction those same assignments can be realized in
a valuation with every later binder still unconstrained. -/
namespace Makoto.S1.SignedTree
open Projection
open Cross (Facts Vars)
open Multi (Cell)
open Blend.Actual (Space)

set_option maxHeartbeats 2000000

def Known (q : Shape) (ρ : Env) (m : Nat) (h : Nat → Int) :=
  ∀ j < m, ρ.ints (q.addr j) = h j

def Counted (q : Shape) (ρ : Env) (d : Nat) (ns : Nat → Nat) :=
  ∀ j < d, ρ.ints (q.atDepth j+6) = ↑(ns j)

variable {q : Shape} {ns : Nat → Nat} {h : Nat → Int} {ρ : Env} {i j m n : Nat}
  {vs : Vars} {hs : Facts} {o : Op} {xs : List Op}

theorem value_eq (ord : o.Good q.loops.length m) (ctx : Known q ρ m h)
    (ctrs : Counted q ρ q.loops.length ns) :
    (o.term q).eval ρ 0 = o.value ns h := by
  cases o with
  | count j => exact ctrs j ord
  | add x y | sub x y | mul x y | div x y | rem x y =>
    simp only [Op.term,E.eval,Op.value,ctx x ord.1,ctx y ord.2]

theorem claim_iff (ord : o.Good q.loops.length m) (ctx : Known q ρ m h)
    (ctrs : Counted q ρ q.loops.length ns) (typed : Typed m h) :
    (o.claim q).eval ρ 0 ↔ o.Domain h ∧ SignedScale.Word (o.value ns h) := by
  have eq := value_eq ord ctx ctrs
  cases o with
  | div x y =>
    change Divisor (ρ.ints (q.addr x)) (ρ.ints (q.addr y)) ↔ _
    rw [ctx x ord.1,ctx y ord.2]
    exact ⟨fun d => ⟨d,quotient_word (typed x ord.1) d⟩,And.left⟩
  | rem x y =>
    change Divisor (ρ.ints (q.addr x)) (ρ.ints (q.addr y)) ↔ _
    rw [ctx x ord.1,ctx y ord.2]
    exact ⟨fun d => ⟨d,remainder_word (typed y ord.2) d⟩,And.left⟩
  | _ => simp only [Op.claim,Op.Domain,SignedSlice.signed_iff,true_and,eq]

theorem Known.next (ctx : Known q ρ (q.factors.length+i) h)
    (eq : ρ.ints (q.offset+i) = o.value ns h) :
    Known q ρ (q.factors.length+i+1) (advance ns h (q.factors.length+i) o) := by
  intro k lt
  by_cases e : k = q.factors.length+i
  · subst k
    simp [Shape.addr,advance,show ¬ q.factors.length+i < q.factors.length by omega,eq]
  rw [advance,if_neg e]
  exact ctx k (by omega)

theorem Indices.next (idx : Indices q h i ρ)
    (eq : ρ.ints (q.k+i) = offset q h i) : Indices q h (i+1) ρ := by
  intro j lt
  by_cases e : j = i
  · subst j
    exact eq
  exact idx j (by omega)

def CastReady (q : Shape) (j : Nat) (hs : Facts) :=
  ∀ τ, Holds τ hs → ∃ h, Known q τ (q.factors.length+q.ops.length) h ∧
    LengthsAt q τ ∧ q.Casts h ∧ Fits q h ∧ Indices q h j τ

theorem casts_valid (b : q.Bounded) (pre : CastReady q j hs)
    (order : j+n = 6) : Valid ((q.casts j n).emit vs hs) := by
  induction n generalizing j hs vs with
  | zero =>
    rw [Nat.add_zero] at order
    subst j
    apply ranges_valid
    intro τ h
    obtain ⟨v,_,len,casts,fit,idx⟩ := pre τ h
    obtain ⟨a,b,c⟩ := (fits_iff casts).mp fit
    exact ⟨(ranges_iff idx len (by decide : 0 < 3)).mpr a,
      (ranges_iff idx len (by decide : 1 < 3)).mpr b,(ranges_iff idx len (by decide : 2 < 3)).mpr c⟩
  | succ n ih =>
    have mem := List.mem_range.mpr (show j < 6 by omega)
    have ref := b.2.2.2.2.2.2.2 j mem
    rw [Shape.casts,prepend,valid_cons]
    refine ⟨?_,ih ?_ (by omega)⟩
    · intro τ x
      obtain ⟨v,cur,_,ok,_⟩ := pre τ x
      apply (word_iff _ _ _).mpr
      change Word 64 (τ.ints (q.addr (q.ends.slot j)))
      rw [cur _ ref]
      exact ok j mem
    intro τ x
    obtain ⟨prior,fact⟩ := holds_append.mp x
    obtain ⟨v,cur,len,ok,fit,idx⟩ := pre τ prior
    exact ⟨v,cur,len,ok,fit,idx.next ((SignedSlice.cast_iff.mp fact).1.trans (cur _ ref))⟩

def OpsReady (q : Shape) (i : Nat) (xs : List Op) (hs : Facts) :=
  ∀ τ, Holds τ hs → ∃ ns h,
    Counted q τ q.loops.length ns ∧ Known q τ (q.factors.length+i) h ∧ LengthsAt q τ ∧
    Typed (q.factors.length+i) h ∧ Checked ns h (q.factors.length+i) xs ∧
    q.Casts (eval ns h (q.factors.length+i) xs) ∧ Fits q (eval ns h (q.factors.length+i) xs)

theorem ops_valid (b : q.Bounded) (ord : Ordered q.loops.length (q.factors.length+i) xs)
    (pre : OpsReady q i xs hs) (len : i+xs.length = q.ops.length) :
    Valid ((q.opsBlock i xs).emit vs hs) := by
  induction xs generalizing i hs vs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    apply casts_valid b _ rfl
    intro τ h
    obtain ⟨_,v,_,cur,arr,_,_,casts,ok⟩ := pre τ h
    exact ⟨v,cur,arr,casts,ok,fun _ lt => by omega⟩
  | cons o xs ih =>
    rw [Ordered] at ord
    rw [Shape.opsBlock,prepend,valid_cons]
    refine ⟨?_,ih ord.2 ?_ (by simp only [List.length_cons] at len; omega)⟩
    · intro τ x
      obtain ⟨c,v,ctr,cur,_,typed,ok,_⟩ := pre τ x
      rw [Checked] at ok
      exact (claim_iff ord.1 cur ctr typed).mpr ok.1
    intro τ x
    obtain ⟨prior,fact⟩ := holds_append.mp x
    obtain ⟨c,v,ctr,cur,arr,typed,ok,last⟩ := pre τ prior
    rw [Checked] at ok
    exact ⟨c,_,ctr,cur.next ((SignedSlice.bind_iff.mp fact).1.trans (value_eq ord.1 cur ctr)),
      arr,typed.next ok.1.2,ok.2,last⟩

def CastModel (q : Shape) (h : Nat → Int) (j : Nat) (hs : Facts) :=
  Space (q.k+j) fun τ => Holds τ hs ∧ Known q τ (q.factors.length+q.ops.length) h ∧
    LengthsAt q τ ∧ τ.ints 4 = 0 ∧ Indices q h j τ

theorem casts_necessary (b : q.Bounded) (pre : CastModel q h j hs) (order : j+n = 6)
    (done : ∀ k < j, Word 64 (offset q h k))
    (valid : Valid ((q.casts j n).emit vs hs)) : q.Casts h ∧ Fits q h := by
  induction n generalizing j hs vs with
  | zero =>
    rw [Nat.add_zero] at order
    subst j
    have casts : q.Casts h := fun i m => done i (List.mem_range.mp m)
    exact ⟨casts,ranges_necessary casts
      (pre.map fun _ p => ⟨p.1,p.2.2⟩) valid⟩
  | succ n ih =>
    rw [Shape.casts,prepend,valid_cons] at valid
    have ref := b.2.2.2.2.2.2.2 j (List.mem_range.mpr (by omega))
    have fit : Word 64 (offset q h j) := by
      obtain ⟨τ,⟨ctx,cur,_⟩,_⟩ := pre [] (fun _ => none)
      have fit : Word 64 (τ.ints (q.addr (q.ends.slot j))) := (word_iff _ _ _).mp (valid.1 τ ctx)
      rw [cur _ ref] at fit
      exact fit
    refine ih ?_ (by omega) ?_ valid.2
    · apply (Space.fill pre [({number := offset q h j} : Cell)] rfl).map
      rintro τ ⟨⟨prior,cur,rest,w,idx⟩,slots,_⟩
      have eq := (Multi.fills_cons.mp slots).1.1
      exact ⟨holds_append.mpr ⟨prior,SignedSlice.cast_iff.mpr ⟨eq.trans (cur _ ref).symm,eq.symm ▸ fit⟩⟩,
        cur,rest,w,idx.next eq⟩
    intro k lt
    by_cases e : k = j
    · exact e.symm ▸ fit
    exact done k (by omega)

def OpsModel (q : Shape) (ns : Nat → Nat) (h : Nat → Int) (i : Nat) (hs : Facts) :=
  Space (q.offset+i) fun τ => Holds τ hs ∧ Counted q τ q.loops.length ns ∧
    Known q τ (q.factors.length+i) h ∧ LengthsAt q τ ∧ τ.ints 4 = 0

theorem ops_necessary (b : q.Bounded) (ord : Ordered q.loops.length (q.factors.length+i) xs)
    (typed : Typed (q.factors.length+i) h)
    (pre : OpsModel q ns h i hs) (len : i+xs.length = q.ops.length)
    (valid : Valid ((q.opsBlock i xs).emit vs hs)) :
    Checked ns h (q.factors.length+i) xs ∧
    q.Casts (eval ns h (q.factors.length+i) xs) ∧ Fits q (eval ns h (q.factors.length+i) xs) := by
  induction xs generalizing i h hs vs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    refine ⟨True.intro,casts_necessary (h := h) b ?_ rfl (fun _ lt => by omega) valid⟩
    exact pre.map fun _ t => ⟨t.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2,fun _ lt => by omega⟩
  | cons o xs ih =>
    rw [Ordered] at ord
    rw [Shape.opsBlock,prepend,valid_cons] at valid
    have fit : o.Domain h ∧ SignedScale.Word (o.value ns h) := by
      obtain ⟨τ,⟨ctx,ctr,cur,_⟩,_⟩ := pre [] (fun _ => none)
      exact (claim_iff ord.1 cur ctr typed).mp (valid.1 τ ctx)
    have next := ih (i := i+1) (vs := vs ++ [("x0_a" ++ toString i,.int)]) (h := advance ns h (q.factors.length+i) o) ord.2
      (hs := hs ++ SignedSlice.bind (q.offset+i) (o.term q)) (typed.next fit.2)
    suffices step : OpsModel q ns (advance ns h (q.factors.length+i) o) (i+1)
        (hs ++ SignedSlice.bind (q.offset+i) (o.term q)) by
      obtain ⟨tail,last⟩ := next step (by simp only [List.length_cons] at len; omega) valid.2
      exact ⟨⟨fit,tail⟩,last⟩
    apply (Space.fill pre [({number := o.value ns h} : Cell)] rfl).map
    rintro τ ⟨⟨prior,ctr,cur,rest,w⟩,slots,_⟩
    have eq := (Multi.fills_cons.mp slots).1.1
    exact ⟨holds_append.mpr ⟨prior,SignedSlice.bind_iff.mpr
      ⟨eq.trans (value_eq ord.1 cur ctr).symm,eq.symm ▸ fit.2⟩⟩,ctr,cur.next eq,rest,w⟩

end Makoto.S1.SignedTree
