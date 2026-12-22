import BlendRunSchedule
import BlendEndpoints

/-! Check just the states needed for a particular run. Induction at
a cut permits arbitrary well-typed contents of the written roots.
All other roots, the original inputs and the enclosing index are fixed. -/
namespace Makoto.S1.Blend
open Forest (Roots State effect Within)
open Grid (tour)
open Dispatch (takeYes)

def Stable (body : Code) (a b : Roots) := ∀ r, body.writes r = false → b r = a r

def Legal (ns : List Nat) (a : Roots) := ∃ s, State ns s a

def singleFactor (v : Int) : SignedSlice.Bounds := ⟨v,v⟩

def Code.Live (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j : Nat)
    (cs : Nat → Int) : Code → Nat → Nat → Roots → Prop
  | .done,_,_,_ => True
  | .call g more,k,cursor,a =>
    g.Fits q.sizes k ∧ more.Live q oracle x i j cs k (cursor+1)
      (if oracle cursor then g.changed k x a else a)
  | .loop b cap f body more,k,cursor,a =>
    let visit := fun u => body.attempts oracle x i j cs (index k u (cs f))
    let xs := tour oracle x visit (seed b i j) cursor a
    seed b i j ≤ cap ∧
    (0 < cap → (Band.single k).Fits cap (singleFactor (cs f))) ∧
    (∀ u < seed b i j, ∀ c arr, Stable body a arr → Legal q.sizes arr →
      body.Live q oracle x i j cs (index k u (cs f)) c arr) ∧
    more.Live q oracle x i j cs k (cursor+xs.length) (effect oracle x xs cursor a)
  | .branch r o t y z more,k,cursor,a =>
    let test := takeYes r o t k a
    let xs := if test then y.attempts oracle x i j cs k cursor a
      else z.attempts oracle x i j cs k cursor a
    k+o < Forest.size q.sizes r ∧
    (test = true → y.Live q oracle x i j cs k cursor a) ∧
    (test = false → z.Live q oracle x i j cs k cursor a) ∧
    more.Live q oracle x i j cs k (cursor+xs.length) (effect oracle x xs cursor a)

variable {c : Code} {a b : Roots} {i j k cursor : Nat} {x : Int}
  {cs : Nat → Int} {oracle : Heap.Oracle} {q : Shape} {hist : List Test}

theorem Stable.visit (h : Stable c a b) :
    Stable c a (effect oracle x (c.attempts oracle x i j cs k cursor b) cursor b) := by
  intro r off
  exact (effect_off fun _ m => Code.attempted off m).trans (h r off)

theorem Stable.seen (h : Stable c a b) (prev : Seen hist 0 a) :
    Seen (retain hist c.writes) 0 b := prev.after h

theorem single_has {f : Nat} (coeff : q.Input cs) (slot : f < q.factors.length) :
    (singleFactor (cs f)).Has (cs f) :=
  ⟨(coeff _ slot).1,Int.le_refl _,Int.le_refl _⟩

theorem Code.Path.live (ok : c.Path q k hist) (seen : Seen hist 0 a)
    (bounded : q.Bounded) (pre : i ≤ q.l) (pre' : j ≤ q.m) (coeff : q.Input cs)
    (ord : c.Bounded q.sizes.length q.factors.length) :
    c.Live q oracle x i j cs k cursor a := by
  induction c generalizing k cursor a hist with
  | done => trivial
  | call g _ next =>
    exact ⟨ok.1,next ok.2 (seen.across ok.1 (oracle cursor) x) ord.2⟩
  | loop flag cap f body more inner next =>
    have high := Nat.le_trans (seed_mono flag pre pre') ok.1
    refine ⟨high,?_,?_,next ok.2.2 (seen.after_loop body f (seed flag i j)) ord.2.2.2⟩
    · intro pos
      have range := (Band.fits_iff (u := Band.single k) (Nat.le_refl _)
        (Shape.factor_ordered bounded ord.2.1) pos).mp (ok.2.1 pos).1
      have h := range k (cap-1) (cs f) ⟨Nat.le_refl _,Nat.le_refl _⟩ (by omega) (coeff f ord.2.1)
      exact Band.of_limits h h
    intro u lt cur arr stable _
    obtain ⟨fits,valid⟩ := ok.2.1 (by omega)
    have v := Band.eval (k := k) fits ⟨Nat.le_refl _,Nat.le_refl _⟩ (show u < cap by omega)
      (coeff f ord.2.1)
    exact inner (valid _ (Band.mem_points.mpr v.2.2.2.2.2)) (stable.seen seen) ord.2.2.1
  | branch r o t y z more yes no next =>
    obtain ⟨_,_,_,_,byes,bno,bnext⟩ := ord
    have ly (v : takeYes r o t k a = true) := ok.2.1 (allows_ok seen ((absolute r o t k a).trans v))
    have lz (v : takeYes r o t k a = false) := ok.2.2.1 (allows_ok seen ((absolute r o t k a).trans v))
    refine ⟨ok.1,fun v => yes (ly v) (seen.extend ((absolute r o t k a).trans v)) byes,
      fun v => no (lz v) (seen.extend ((absolute r o t k a).trans v)) bno,
      next ok.2.2.2 (seen.shared y z (takeYes r o t k a) (ns := q.sizes) ?_) bnext⟩
    cases v : takeYes r o t k a with
    | true => exact Code.within pre pre' coeff byes (ly v) (seen.extend ((absolute r o t k a).trans v))
    | false => exact Code.within pre pre' coeff bno (lz v) (seen.extend ((absolute r o t k a).trans v))

end Makoto.S1.Blend
