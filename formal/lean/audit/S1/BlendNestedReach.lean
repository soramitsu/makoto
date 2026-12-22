import BlendNestedFork

/-! At each prefix, construct every permitted coloring of the current
array versions. The syntactic separation test rules out demanding a
fresh sample on a root whose previous observation was forgotten.
A second test checks only pinned addresses in the two endpoint models.
Written roots at loop cuts receive new arrays and may be sampled again. -/
namespace Makoto.S1.Blend
open Projection
open Forest (Cursor Piece)
open Multi (Cell Fills fills_append fills_cons scalar)
open Chain (pick)
open Cross (Vars Facts)

def forget (frozen : List Nat) (hist : List Test) (writes : Nat → Bool) :=
  (hist.filter (fun p => writes p.r)).map Test.r ++ frozen

def frameRoots (frozen : List Nat) (hist : List Test) (body : Code) :=
  (hist.map Test.r ++ frozen).filter (fun r => !(body.writes r))

def Code.separate (frozen : List Nat) (hist : List Test) : Code → Bool
  | .done => true
  | .call g more =>
    let w := fun r => g.a.root == r || g.c.root == r
    more.separate (forget frozen hist w) (retain hist w)
  | .loop _ _ _ body more =>
    body.separate (frameRoots frozen hist body) [] &&
    more.separate (frozen.filter (fun j => !(body.writes j))) (retain hist body.writes)
  | .branch r o t y z more =>
    let w := fun j => y.writes j || z.writes j
    !(frozen.contains r) &&
    y.separate frozen (⟨r,o,t,true⟩::hist) && z.separate frozen (⟨r,o,t,false⟩::hist) &&
    more.separate (forget frozen hist w) (retain hist w)

def Code.Separated (c : Code) := c.separate [] []

-- The endpoint models can paint distinct addresses of one root
-- independently. Track the absolute address in each model. Never
-- compare the low endpoint of one model with the high of the other.
structure Pin where
  root : Nat
  low : Nat
  high : Nat

def pin (u : Band) (p : Test) : Pin := ⟨p.r,u.lo+p.o,u.hi+p.o⟩
def Pin.address (p : Pin) (high : Bool) := if high then p.high else p.low
def Pin.clear (r : Nat) (u : Band) (o : Nat) (p : Pin) : Bool :=
  p.root != r || (p.low != u.lo+o && p.high != u.hi+o)

def lock (u : Band) (frozen : List Pin) (hist : List Test) (writes : Nat → Bool) :=
  (hist.filter (fun p => writes p.r)).map (pin u) ++ frozen
def keep (frozen : List Pin) (body : Code) :=
  frozen.filter (fun p => !(body.writes p.root))

def Code.apart (q : Shape) : Code → Band → List Pin → List Test → Bool
  | .done,_,_,_ => true
  | .call g more,u,frozen,hist =>
    let w := fun r => g.a.root == r || g.c.root == r
    more.apart q u (lock u frozen hist w) (retain hist w)
  | .loop _ cap f body more,u,frozen,hist =>
    body.apart q (u.next cap (q.factor f)) (keep (hist.map (pin u) ++ frozen) body) [] &&
    more.apart q u (keep frozen body) (retain hist body.writes)
  | .branch r o t y z more,u,frozen,hist =>
    let w := fun j => y.writes j || z.writes j
    frozen.all (Pin.clear r u o) &&
    y.apart q u frozen (⟨r,o,t,true⟩::hist) && z.apart q u frozen (⟨r,o,t,false⟩::hist) &&
    more.apart q u (lock u frozen hist w) (retain hist w)

def Shape.Apart (q : Shape) := q.code.apart q ⟨q.low,q.l⟩ [] []

theorem keep_roots (xs : List Pin) (body : Code) :
    (keep xs body).map Pin.root = (xs.map Pin.root).filter (fun r => !(body.writes r)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : body.writes x.root <;> simp [keep,e] at ih ⊢ <;> exact ih

theorem pin_roots (u : Band) (hist : List Test) : (hist.map (pin u)).map Pin.root = hist.map Test.r := by
  rw [List.map_map]
  rfl

theorem Code.apart_of_separate {q : Shape} {c : Code} {hist : List Test}
    {frozen : List Pin} {u : Band}
    (ok : c.separate (frozen.map Pin.root) hist = true) : c.apart q u frozen hist = true := by
  induction c generalizing frozen hist u with
  | done => rfl
  | call g more tail =>
    rw [apart]
    apply tail
    simpa only [lock,List.map_append,pin_roots] using ok
  | loop b cap f body more inner tail =>
    simp only [separate,Bool.and_eq_true,frameRoots] at ok
    rw [apart,Bool.and_eq_true]
    constructor
    · apply inner
      rw [keep_roots,List.map_append,pin_roots]
      exact ok.1
    apply tail
    rw [keep_roots]
    exact ok.2
  | branch r o t y z more left right tail =>
    simp only [separate,Bool.and_eq_true,Bool.not_eq_true'] at ok
    simp only [apart,Bool.and_eq_true]
    refine ⟨⟨⟨?_,left ok.1.1.2⟩,right ok.1.2⟩,tail ?_⟩
    · apply List.all_eq_true.mpr
      intro p hp
      have off : r ∉ frozen.map Pin.root := by simpa using ok.1.1.1
      have ne : p.root ≠ r := fun eq => off (List.mem_map.mpr ⟨p,hp,eq⟩)
      simp [Pin.clear,ne]
    simpa only [lock,List.map_append,pin_roots] using ok.2

namespace Nested

def Reach (q : Shape) (high : Bool) (f : Paint) (s : Cursor) (i k : Nat) (hs : Facts) :=
  ∀ xs : List Cell, ∃ ρ, Fills ρ s.base xs ∧ Inputs q high ρ ∧ ρ.ints i = ↑k ∧
    Painted ρ f q.sizes s.root ∧ ∀ u ≥ s.base, Holds (pick ρ u) hs

def Flexible (q : Shape) (high : Bool) (frozen : List Pin) (hist : List Test)
    (s : Cursor) (i k : Nat) (hs : Facts) :=
  ∃ old, Agree old k hist ∧
    ∀ f, Agree f k hist →
      (∀ p ∈ frozen, f p.root (p.address high) = old p.root (p.address high)) →
      Reach q high f s i k hs

def Both (q : Shape) (frozen : List Pin) (hist : List Test)
    (s : Cursor) (i : Nat) (u : Band) (hs : Facts) :=
  ∀ high, Flexible q high frozen hist s i (point u high) hs

variable {q : Shape} {high : Bool} {s w : Cursor} {i k r o t : Nat} {f : Paint} {a : Cut} {p : Piece}
  {hs : Facts} {vs : Vars} {frozen : List Pin} {hist : List Test} {u : Band}

theorem first (b : q.Bounded) :
    Both q [] [] (startCursor q.sizes.length q.factors.length) q.sizes.length ⟨q.low,q.l⟩ q.entry := by
  intro high
  refine ⟨fun _ _ => ⟨0,by decide⟩,by simp [Agree],?_⟩
  intro f _ _ ys
  let js := List.range q.sizes.length
  let ns := cells f q.sizes js
  let vals := [scalar (start q high),scalar 0,scalar q.m]
  let fs : List Cell := (List.range q.factors.length).map (fun r => { number := coeff q high r })
  let xs := ns ++ vals ++ fs
  let τ := Multi.envOf (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp (Multi.full (xs ++ ys))
  have n : ns.length = q.sizes.length := by simp [ns,cells,js]
  have vs : vals.length = 3 := rfl
  have len : xs.length = q.sizes.length+3+q.factors.length := by simp [xs,n,vs,fs,Nat.add_assoc]
  rw [len,Nat.zero_add] at r
  simp only [xs,fills_append,List.length_append,n,vs,Nat.zero_add] at l
  obtain ⟨⟨arr,init⟩,factors⟩ := l
  simp only [vals,fills_cons] at init
  obtain ⟨lo,zero,hi,_⟩ := init
  have inputs : Inputs q high τ := by
    refine ⟨lo.1,zero.1,hi.1,?_⟩
    intro j hj
    exact (factors j {number := coeff q high j} (by simp [fs,hj])).1
  have roots : Painted τ f q.sizes id := by
    intro j hj
    have e := (arr j {bytes := image f q.sizes j} (by simp [ns,cells,js,hj])).2.2
    simpa only [Nat.zero_add,id] using e
  exact ⟨τ,r,inputs,lo.1,roots,fun v _ => entry b inputs roots v⟩

theorem Flexible.one (pre : Flexible q high frozen hist s i k hs) :
    ∃ f, Reach q high f s i k hs := by
  obtain ⟨f,h,access⟩ := pre
  exact ⟨f,access f h (fun _ _ => rfl)⟩

theorem Reach.after (pre : Reach q high f s i k hs) (skip : Skip q high f i k s p) :
    Reach q high f p.next i k (hs ++ p.facts) := by
  obtain ⟨xs,width,tr⟩ := skip
  intro ys
  obtain ⟨τ,lay,inputs,idx,roots,ready⟩ := pre (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  refine ⟨τ,r,inputs,idx,(tr τ p.next.base (Nat.le_refl _) inputs idx roots l).2,?_⟩
  intro v later
  exact holds_append.mpr ⟨ready v (by omega),(tr τ v later inputs idx roots l).1⟩

theorem Flexible.after (pre : Flexible q high frozen hist s i (point u high) hs) (writes : Nat → Bool)
    (skip : ∀ f, Agree f (point u high) hist → Skip q high f i (point u high) s p) :
    Flexible q high (lock u frozen hist writes) (retain hist writes)
      p.next i (point u high) (hs ++ p.facts) := by
  obtain ⟨old,h,access⟩ := pre
  refine ⟨old,h.keep writes,?_⟩
  intro f ag same
  have prior : Agree f (point u high) hist := by
    intro test mem
    by_cases w : writes test.r = true
    · have stale : pin u test ∈ (hist.filter (fun p => writes p.r)).map (pin u) :=
        List.mem_map_of_mem (f := pin u) (List.mem_filter.mpr ⟨mem,w⟩)
      have fixed := same _ (List.mem_append.mpr (Or.inl stale))
      have eq : f test.r (point u high + test.o) = old test.r (point u high + test.o) := by
        cases high <;> exact fixed
      rw [eq]
      exact h test mem
    exact ag test (List.mem_filter.mpr ⟨mem,by simp [w]⟩)
  exact (access f prior fun _ hr => same _ (List.mem_append.mpr (Or.inr hr))).after (skip f prior)

theorem Flexible.arm (b : q.Bounded) (pre : Flexible q high frozen hist s i (point u high) hs)
    (fresh : frozen.all (Pin.clear r u o) = true) (root : r < q.sizes.length) (lo : 0 < t) (hi : t < 256)
    (safe : point u high + o < Forest.size q.sizes r) {side : Bool}
    (allowed : allows hist r o t side = true)
    (base : w.base = s.base+4) (same : w.root = s.root) :
    Flexible q high frozen (⟨r,o,t,side⟩::hist) w i (point u high) (hs ++ (load s i r o).facts ++
      [Multi.guardFact (s.base+3) (s.base+2) t,Cross.test (s.base+3) side]) := by
  obtain ⟨old,ok,pre⟩ := pre
  obtain ⟨now,ag,eq⟩ := ok.set lo hi allowed
  refine ⟨now,ag,?_⟩
  intro f seen sameOld ys
  have prior : Agree f (point u high) hist := fun p mem => seen p (List.mem_cons_of_mem _ mem)
  have test : testAt f r (point u high) o t = side := seen _ List.mem_cons_self
  have locked (p : Pin) (mem : p ∈ frozen) :
      f p.root (p.address high) = old p.root (p.address high) := by
    refine (sameOld _ mem).trans (eq _ _ ?_)
    rintro ⟨root,addr⟩
    have free := List.all_eq_true.mp fresh p mem
    cases high <;> simp [Pin.clear,root,point,Pin.address] at free addr <;> simp_all
  have access := pre f prior locked
  obtain ⟨τ,lay,inputs,idx,roots,ready⟩ := access (sample f r (point u high) o t ++ ys)
  obtain ⟨l,out⟩ := fills_append.mp lay
  rw [show (sample f r (point u high) o t).length = 4 by rfl,← base] at out
  refine ⟨τ,out,inputs,idx,same.symm ▸ roots,?_⟩
  intro v later
  obtain ⟨read,flag,eq⟩ := sample_ok b root safe idx roots l v
  exact holds_append.mpr ⟨holds_append.mpr ⟨ready v (by omega),read⟩,
    holds_cons.mpr ⟨flag,Cross.holds_one.mpr (eq.trans test)⟩⟩

theorem guard_bound (pre : Flexible q high frozen hist s i k hs)
    (root : r < q.sizes.length) (good : Valid ((load s i r o).emit vs hs)) :
    k+o < Forest.size q.sizes r := by
  obtain ⟨f,reach⟩ := pre.one
  obtain ⟨τ,lay,_,idx,roots,ready⟩ := reach [scalar (k+o)]
  have val : τ.ints s.base = ↑(k+o) := (fills_cons.mp lay).1.1
  have prior := ready _ (Nat.le_refl _)
  obtain ⟨first,last⟩ := valid_cons.mp good
  have eq : (Cross.add i o).eval (pick τ s.base) 0 = ↑(k+o) := by
    simp [Cross.add,E.eval,pick,idx]
  have small := (word_iff _ _ (Cross.add i o)).mp (first _ prior)
  rw [eq] at small
  have add : Holds (pick τ s.base) (Cross.asNum s.base (Cross.add i o)) := by
    rw [Cross.asNum_iff,eq]
    exact ⟨val,show Word 64 (τ.ints s.base) by rw [val]; exact small⟩
  have high : τ.ints s.base < ↑(τ.lists (s.root r)).length :=
    (valid_cons.mp last).1 (pick τ s.base) (holds_append.mpr ⟨prior,add⟩)
  rwa [val,roots.lengths r root,Int.ofNat_lt] at high

end Nested
end Makoto.S1.Blend
