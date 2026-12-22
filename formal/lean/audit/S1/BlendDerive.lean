import BlendReply
import BlendActualFork
import BlendActualCut

/-! Build a model of the emitted facts for each actual run. At every
reachable program point its prefix can be extended to the binders of
the next row. The derivation uses no interval or address filter. -/
namespace Makoto.S1.Blend.Actual
open Projection
open Forest (Cursor Piece Roots Within effect Attempts modified)
open Grid (tour Visit)
open Dispatch (takeYes)
open Cross (Facts Vars)

variable {q : Shape} {d : Input q} {s : Cursor} {a b : Roots} {c : Code} {oracle : Heap.Oracle}
  {cursor k i j n : Nat} {hs : Facts} {vs : Vars}

abbrev calls (d : Input q) (oracle : Heap.Oracle) (c : Code) :=
  c.attempts oracle d.arg d.first d.second d.factors

structure Derived (d : Input q) (oracle : Heap.Oracle) (c : Code) (k cursor : Nat) (a : Roots) : Prop where
  live : c.Live q oracle d.arg d.first d.second d.factors k cursor a
  within : Within q.sizes (calls d oracle c k cursor a)
  legal : Legal q.sizes (effect oracle d.arg (calls d oracle c k cursor a) cursor a)
  plan : ∀ s i j, Plan d s i k a (effect oracle d.arg (calls d oracle c k cursor a) cursor a)
    (c.gen q.sizes i j s)

theorem within_append {xs ys : Attempts} (left : Within q.sizes xs) (right : Within q.sizes ys) :
    Within q.sizes (xs ++ ys) := by
  intro u mem
  exact (List.mem_append.mp mem).elim (left u) (right u)

theorem visits {f : Nat} (start : Legal q.sizes b) (off : Stable c a b)
    (each : ∀ u < n, ∀ cur arr, Stable c a arr → Legal q.sizes arr →
      Derived d oracle c (index k u (d.factors f)) cur arr) :
    let visit := fun u => calls d oracle c (index k u (d.factors f))
    let xs := tour oracle d.arg visit n cursor b
    Within q.sizes xs ∧ Legal q.sizes (effect oracle d.arg xs cursor b) ∧
      Stable c a (effect oracle d.arg xs cursor b) := by
  induction n generalizing b cursor with
  | zero => exact ⟨by simp [tour,Within],start,off⟩
  | succ u ih =>
    have current := each u (by omega) cursor b off start
    obtain ⟨tail,finish,kept⟩ := ih
      (cursor := cursor+(calls d oracle c (index k u (d.factors f)) cursor b).length)
      current.legal off.visit (fun n lt => each n (by omega))
    simp only [tour,Forest.effect_append]
    exact ⟨within_append current.within tail,finish,kept⟩

set_option maxHeartbeats 3200000 in
theorem derive (bound : q.Bounded) (ord : c.Bounded q.sizes.length q.factors.length)
    (good : Valid ((c.gen q.sizes i j s).emit vs hs)) (legal : Legal q.sizes a)
    (pre : Reach d s i k a hs) : Derived d oracle c k cursor a := by
  induction c generalizing s i j vs hs k cursor a with
  | done =>
    refine ⟨True.intro,by simp [calls,Code.attempts,Within],legal,?_⟩
    intro r m z P space given
    exact space.map fun τ h => ⟨h,holds_nil _,given τ h⟩
  | call g more ih =>
    obtain ⟨one,rest⟩ := ArrayCall.valid_append.mp good
    have fits := pre.call legal ord.1 one
    have next : Legal q.sizes (if oracle cursor then g.changed k d.arg a else a) := by
      split
      · exact changed_legal d legal ord.1 fits
      exact legal
    have tail := ih (cursor := cursor+1) ord.2 rest next
      (pre.after (Plan.call bound legal ord.1 fits (oracle cursor)))
    refine ⟨⟨fits,tail.live⟩,?_,tail.legal,fun _ _ _ => Plan.seq
      (Plan.call bound legal ord.1 fits (oracle cursor)) (tail.plan _ _ _)⟩
    intro v mem
    rw [calls,Code.attempts] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨ord.1,fits⟩
    exact tail.within v m
  | loop flag cap f body more inner next =>
    let u : Cut := ⟨⟨q.sizes,cuts q.sizes.length body,s,flag,cap,j⟩,i,f⟩
    let p := body.gen q.sizes (u.r+8) (j+1) u.inside
    obtain ⟨block,rest⟩ := ArrayCall.valid_append.mp good
    change Valid ((u.block p).emit vs hs) at block
    have high : seed flag d.first d.second ≤ cap := Reach.entry_bound (u := u) pre bound rfl block
    have fit := Reach.fits (u := u) (body := body) pre bound rfl ord.1 rfl ord.2.1 legal block
    simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at block
    have each : ∀ n < seed flag d.first d.second, ∀ cur arr, Stable body a arr →
        Legal q.sizes arr → Derived d oracle body (index k n (d.factors f)) cur arr := by
      intro n lt cur arr kept fresh
      have small : n < u.cap := Nat.lt_of_lt_of_le lt high
      exact inner ord.2.2.1 block.2 fresh
        (Reach.descend (u := u) pre bound rfl ord.1 rfl ord.2.1 small fresh kept (fit (by omega)))
    let visit := fun n => calls d oracle body (index k n (d.factors f))
    let xs := tour oracle d.arg visit (seed flag d.first d.second) cursor a
    obtain ⟨within,last,kept⟩ := visits (cursor := cursor) legal (fun _ _ => rfl) each
    have tail := next (cursor := cursor+xs.length) ord.2.2.2 rest last
      (pre.after (Plan.exit (u := u) (p := p) bound rfl ord.1 rfl last kept))
    refine ⟨⟨high,fit,fun n lt cur arr off h => (each n lt cur arr off h).live,tail.live⟩,
      within_append within tail.within,?_,?_⟩
    · simp only [calls,Code.attempts,Forest.effect_append]
      exact tail.legal
    intro r m z
    simp only [calls,Code.attempts,Forest.effect_append,Code.gen]
    let cut : Cut := ⟨⟨q.sizes,cuts q.sizes.length body,r,flag,cap,z⟩,m,f⟩
    exact Plan.seq (Plan.exit (u := cut) (p := body.gen q.sizes (cut.r+8) (z+1) cut.inside)
      bound rfl ord.1 rfl last kept) (tail.plan _ _ _)
  | branch r o t y z more left right next =>
    obtain ⟨root,_,_,_,byes,bno,bnext⟩ := ord
    rw [Code.gen] at good
    obtain ⟨checks,fork⟩ := ArrayCall.valid_append.mp good
    obtain ⟨arms,rest⟩ := ArrayCall.valid_append.mp fork
    obtain ⟨yes,no⟩ := ArrayCall.valid_append.mp arms
    have fit := pre.guard_bound legal root checks
    let side := takeYes r o t k a
    let xs := if side then calls d oracle y k cursor a else calls d oracle z k cursor a
    let out := effect oracle d.arg xs cursor a
    have l (h : side = true) : Derived d oracle y k cursor a :=
      left byes yes legal (pre.arm bound legal root fit h rfl rfl)
    have m (h : side = false) : Derived d oracle z k cursor a :=
      right bno no legal (pre.arm bound legal root fit h rfl rfl)
    have run : Within q.sizes xs ∧ Legal q.sizes out := by
      cases flag : side with
      | true => simpa only [out,xs,flag,if_true] using And.intro (l flag).within (l flag).legal
      | false => simpa only [out,xs,flag,Bool.false_eq_true,if_false] using
          And.intro (m flag).within (m flag).legal
    have join (v : Cursor) (w depth : Nat) :
        let read := load v w r o
        let p := y.gen q.sizes w depth read.next.enter
        let mid := z.gen q.sizes w (depth+y.loops) {p.next with root := v.root, base := read.next.base+1}
        let last := z.gen q.sizes w (depth+y.loops) {p.next with root := v.root}
        Plan d v w k a out (read.seq (read.next.join (v.base+2) t
          (modified q.sizes.length p.next last.next) p mid last)) := by
      apply Plan.fork bound legal root fit
      · exact Nested.grows (q := q) (s := (load v w r o).next.enter)
      · exact Nested.grows (q := q) (s := {(y.gen q.sizes w depth (load v w r o).next.enter).next with root := v.root})
      · intro hit
        simp only [out,xs,side,hit,if_true]
        exact (l hit).plan _ _ _
      intro hit
      simp only [out,xs,side,hit,Bool.false_eq_true,if_false]
      exact (m hit).plan _ _ _
    have ctx := pre.after (join s i j)
    simp only [Piece.seq,← List.append_assoc] at ctx
    have tail := next (cursor := cursor+xs.length) bnext rest run.2 ctx
    refine ⟨⟨fit,fun h => (l h).live,fun h => (m h).live,tail.live⟩,
      within_append run.1 tail.within,?_,?_⟩
    · simp only [calls,Code.attempts,Forest.effect_append]
      exact tail.legal
    intro v w depth
    simp only [calls,Code.attempts,Forest.effect_append,Code.gen]
    exact Plan.assoc (Plan.seq (join v w depth) (tail.plan _ _ _))

end Makoto.S1.Blend.Actual
