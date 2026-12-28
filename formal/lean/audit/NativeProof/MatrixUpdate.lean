import audit.NativeProof.MatrixAccumulate
import audit.NativeProof.MatrixFold

namespace NativeProof.MatrixUpdate
open CoreExec MatrixWire
open Comparison (Scratch)
open ProductLoop (writes)
open MatrixFold (Bucket)
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def bounded (s : Bucket) (r : Nat) :=
  s.a ≤ r*(0xffffffff*0xffff) ∧ s.b ≤ r*(0xffffffff*0xffff)

def nextBound {s : Bucket} {r : Nat} (h : bounded s r) : bounded s (r+1) := by
  have increase := Nat.mul_le_mul_right (0xffffffff*0xffff) (Nat.le_succ r)
  exact ⟨Nat.le_trans h.1 increase,Nat.le_trans h.2 increase⟩

def retained (s t : Bucket) : Prop := t.wide = false → s.wide=false ∧ t.pos=s.pos ∧ t.neg=s.neg

def consistent (s : Bucket) : Prop := s.wide=false →
  Limbs.eval (Addition.normalized s.pos)=0 ∧ Limbs.eval (Addition.normalized s.neg)=0

theorem preserve {s t : Bucket} (step : retained s t) (old : consistent s) : consistent t := by
  intro small
  obtain ⟨wasSmall,hp,hn⟩ := step small
  rw [hp,hn]
  exact old wasSmall

theorem sameWide (s : Bucket) : retained s s := fun h => ⟨h,rfl,rfl⟩

def shortResult (m : Input) (r c : Nat) (s : Bucket) :=
  if (cell m r c).negative then {s with b := s.b + field m r c 1 * weight m r}
  else {s with a := s.a + field m r c 1 * weight m r}

theorem accept_short (p : Nat → Option Fn) (fuel : Nat) {m : Input} (z : Cursor m)
    (s : Bucket) (st : Scratch) (tail : List Stmt) (range : bounded s (MatrixRead.row z))
    (sign : field m (MatrixRead.row z) (MatrixRead.col z) 0 ≤ 1)
    (nz : weight m (MatrixRead.row z) ≠ 0)
    (eligible : MatrixClassify.eligible (field m (MatrixRead.row z) (MatrixRead.col z) 1)
      (field m (MatrixRead.row z) (MatrixRead.col z) 2) (weight m (MatrixRead.row z)) = true)
    (accept : Matrix.result p (fuel+12) (MatrixClassify.frame m (MatrixRead.row z) (MatrixRead.col z)
      (Addition.normalized s.pos) (Addition.normalized s.neg) s.a s.b s.wide (weight m (MatrixRead.row z))
      (field m (MatrixRead.row z) (MatrixRead.col z) 0) (field m (MatrixRead.row z) (MatrixRead.col z) 1)
      (field m (MatrixRead.row z) (MatrixRead.col z) 2) st) (Matrix.shortRow ++ tail) = some (.flag true)) :
    let r := MatrixRead.row z
    let c := MatrixRead.col z
    let t := shortResult m r c s
    bounded t (r+1) ∧ MatrixFold.transition m r c s t ∧ retained s t ∧ ∃ st',
      Matrix.result p fuel (MatrixRead.frame m r c (Addition.normalized t.pos) (Addition.normalized t.neg)
        t.a t.b t.wide st') tail = some (.flag true) := by
  let r := MatrixRead.row z
  let c := MatrixRead.col z
  let l := field m r c 1
  let w := weight m r
  obtain ⟨high,hl,hw⟩ := MatrixClassify.eligible_iff _ _ _ |>.mp eligible
  have validIndex : r < 65536 := Nat.lt_of_lt_of_le z.hr (rows_bound _)
  have retained := nextBound range
  have changeRow := MatrixFold.short_add m r c s high
  dsimp only
  refine ⟨?_,changeRow,?_,?_⟩
  · unfold bounded shortResult
    cases neg : (cell m r c).negative
    · exact ⟨(MatrixFold.short_fits _ _ _ _ validIndex range.1 hl hw).2.2, retained.2⟩
    · exact ⟨retained.1,(MatrixFold.short_fits _ _ _ _ validIndex range.2 hl hw).2.2⟩
  · unfold shortResult
    cases (cell m (MatrixRead.row z) (MatrixRead.col z)).negative <;> exact fun h => ⟨h,rfl,rfl⟩
  · by_cases negative : field m (MatrixRead.row z) (MatrixRead.col z) 0 = 1
    · have valid := MatrixFold.short_fits r s.b l w validIndex range.2 hl hw
      let u : MatrixAccumulate.Small := ⟨s.b,l,w,valid.1,valid.2.1,nz⟩
      have run := MatrixAccumulate.short_negative p u fuel m r c (Addition.normalized s.pos)
        (Addition.normalized s.neg) s.a s.wide (field m r c 2) st tail
      change Matrix.result p _ (MatrixClassify.frame _ r c _ _ _ _ _ _ (field m r c 0) _ _ _) _ = _ at accept
      rw [negative] at accept
      have survive := run.symm.trans accept
      simp only [shortResult,cell,negative,decide_true,↓reduceIte]
      exact ⟨_,survive⟩
    · have zero : field m (MatrixRead.row z) (MatrixRead.col z) 0 = 0 := by omega
      have valid := MatrixFold.short_fits r s.a l w validIndex range.1 hl hw
      let u : MatrixAccumulate.Small := ⟨s.a,l,w,valid.1,valid.2.1,nz⟩
      have run := MatrixAccumulate.short_positive p u fuel m r c (Addition.normalized s.pos)
        (Addition.normalized s.neg) s.b s.wide (field m r c 2) st tail
      change Matrix.result p _ (MatrixClassify.frame _ r c _ _ _ _ _ _ (field m r c 0) _ _ _) _ = _ at accept
      rw [zero] at accept
      have survive := run.symm.trans accept
      simp only [shortResult,cell,negative,decide_false,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,survive⟩

theorem accept_product (p : Nat → Option Fn) (pid aid fuel : Nat) (fn : p pid=some (Product.compiled aid))
    (adder : p aid=some Addition.compiled) {m : Input} (z : Cursor m)
    (s : Bucket) (st : Scratch) (tail : List Stmt) (range : bounded s (MatrixRead.row z))
    (sign : field m (MatrixRead.row z) (MatrixRead.col z) 0 ≤ 1)
    (accept : Matrix.result p (fuel+302) (MatrixClassify.frame m (MatrixRead.row z) (MatrixRead.col z)
      (Addition.normalized s.pos) (Addition.normalized s.neg) s.a s.b s.wide (weight m (MatrixRead.row z))
      (field m (MatrixRead.row z) (MatrixRead.col z) 0) (field m (MatrixRead.row z) (MatrixRead.col z) 1)
      (field m (MatrixRead.row z) (MatrixRead.col z) 2) st) (Matrix.wideNonzero pid ++ tail) = some (.flag true)) :
    let r := MatrixRead.row z
    let c := MatrixRead.col z
    ∃ t st', bounded t (r+1) ∧ MatrixFold.transition m r c s t ∧ retained s t ∧
      Matrix.result p (fuel+295) (MatrixRead.frame m r c (Addition.normalized t.pos) (Addition.normalized t.neg)
        t.a t.b t.wide st') tail = some (.flag true) := by
  let r := MatrixRead.row z
  let c := MatrixRead.col z
  let l := field m r c 1
  let h := field m r c 2
  let w := weight m r
  have lowFit : l < 2^64 := field_fits m _ _ 1 z.hr z.hc (by decide)
  have highFit : h < 2^64 := field_fits m _ _ 2 z.hr z.hc (by decide)
  have weightFit : w < 2^64 := weight_fits m _ z.hr
  dsimp only
  change Matrix.result p _ (MatrixClassify.frame m r c _ _ _ _ _ w (field m r c 0) l h st) _ = _ at accept
  by_cases sg : field m (MatrixRead.row z) (MatrixRead.col z) 0=1
  · let res := ProductLoop.expected s.neg l h w
    have obs := ProductLoop.all_words p pid aid fn adder s.neg l h w fuel lowFit highFit weightFit
    change observe p _ _ _ _ = some (.flag res.1, some (.words (Addition.normalized res.2))) at obs
    rw [sg,MatrixAccumulate.wide_negative p pid (fuel+294) m r c _ _ _ _ _ _ w l h st tail _ obs] at accept
    cases bit : res.1 with
    | false => simp [bit] at accept
    | true =>
      simp only [bit,↓reduceIte] at accept
      rw [bit] at obs
      have math := (ProductLoop.arithmetic p pid aid fn adder s.neg l h w fuel lowFit highFit weightFit _ obs).2
      refine ⟨{s with neg:=res.2,wide:=true},_,nextBound range,?_,by simp [retained],accept⟩
      apply MatrixFold.wide_add
      · simp [MatrixFold.delta,cell,sg]
      · simpa [MatrixFold.delta,cell,sg,l,h,w,r,c,Nat.mul_comm] using math
  · have zero : field m (MatrixRead.row z) (MatrixRead.col z) 0=0 := by omega
    let res := ProductLoop.expected s.pos l h w
    have obs := ProductLoop.all_words p pid aid fn adder s.pos l h w fuel lowFit highFit weightFit
    change observe p _ _ _ _ = some (.flag res.1, some (.words (Addition.normalized res.2))) at obs
    rw [zero,MatrixAccumulate.wide_positive p pid (fuel+294) m r c _ _ _ _ _ _ w l h st tail _ obs] at accept
    cases bit : res.1 with
    | false => simp [bit] at accept
    | true =>
      simp only [bit,↓reduceIte] at accept
      rw [bit] at obs
      have math := (ProductLoop.arithmetic p pid aid fn adder s.pos l h w fuel lowFit highFit weightFit _ obs).2
      refine ⟨{s with pos:=res.2,wide:=true},_,nextBound range,?_,by simp [retained],accept⟩
      apply MatrixFold.wide_add
      · simpa [MatrixFold.delta,cell,sg,l,h,w,r,c,Nat.mul_comm] using math
      · simp [MatrixFold.delta,cell,sg]

theorem select (p : Nat → Option Fn) (pid aid fuel : Nat) (fn : p pid=some (Product.compiled aid))
    (adder : p aid=some Addition.compiled) {m : Input} (z : Cursor m) (s : Bucket)
    (st : Scratch) (tail : List Stmt) (range : bounded s (MatrixRead.row z))
    (sign : field m (MatrixRead.row z) (MatrixRead.col z) 0 ≤ 1)
    (nz : weight m (MatrixRead.row z) ≠ 0)
    (accept : Matrix.result p (fuel+340) (MatrixClassify.frame m (MatrixRead.row z) (MatrixRead.col z)
      (Addition.normalized s.pos) (Addition.normalized s.neg) s.a s.b s.wide (weight m (MatrixRead.row z))
      (field m (MatrixRead.row z) (MatrixRead.col z) 0) (field m (MatrixRead.row z) (MatrixRead.col z) 1)
      (field m (MatrixRead.row z) (MatrixRead.col z) 2) st) (Matrix.classify ++ Matrix.addRow pid ++ tail) = some (.flag true)) :
    let r := MatrixRead.row z
    let c := MatrixRead.col z
    ∃ f t st', fuel+310 ≤ f ∧ f ≤ fuel+340 ∧ bounded t (r+1) ∧ MatrixFold.transition m r c s t ∧ retained s t ∧
      Matrix.result p f (MatrixRead.frame m r c (Addition.normalized t.pos) (Addition.normalized t.neg)
        t.a t.b t.wide st') tail = some (.flag true) := by
  let r := MatrixRead.row z
  let c := MatrixRead.col z
  let w := weight m r
  let sg := field m r c 0
  let l := field m r c 1
  let h := field m r c 2
  dsimp only
  have split := MatrixClassify.classify p m r c (Addition.normalized s.pos) (Addition.normalized s.neg) s.a s.b s.wide
    w sg l h (fuel+333) st (Matrix.addRow pid ++ tail)
  obtain ⟨n, state, bound, move⟩ := split
  change Matrix.result p _ _ (Matrix.classify ++ (Matrix.addRow pid ++ tail)) = _ at accept
  rw [move] at accept
  let rest := fuel+340-n-1
  rw [show fuel+333+7-n=rest+1 by dsimp [rest]; omega, MatrixAccumulate.dispatch] at accept
  cases kind : MatrixClassify.eligible l h w with
  | true =>
    rw [kind] at accept
    change Matrix.result p rest _ (Matrix.shortRow ++ tail) = _ at accept
    rw [show rest=(rest-12)+12 by dsimp [rest]; omega] at accept
    obtain ⟨hbound,change,memory,st',survive⟩ := accept_short p (rest-12) z s _ tail range sign nz kind accept
    exact ⟨_,_,_,by dsimp [rest]; omega, by dsimp [rest]; omega, hbound, change,memory,survive⟩
  | false =>
    rw [kind] at accept
    change Matrix.result p rest _ (Matrix.wideRow pid ++ tail) = _ at accept
    obtain ⟨g,s',hg,route⟩ := MatrixAccumulate.routeWide p pid (rest-5) m r c _ _ s.a s.b s.wide w sg l h
      (MatrixClassify.setShort state false) tail
    rw [show rest=rest-5+5 by dsimp [rest]; omega] at accept
    rw [route] at accept
    by_cases empty : l=0 ∧ h=0
    · rw [if_pos empty] at accept
      exact ⟨_,s,_,by dsimp [rest]; omega, by dsimp [rest]; omega,
        nextBound range, MatrixFold.skip_zero_cell m r c s empty.1 empty.2, sameWide s,accept⟩
    · rw [if_neg empty] at accept
      let rem := rest-5+5-g
      change Matrix.result p rem _ (Matrix.wideNonzero pid ++ tail) = _ at accept
      rw [show rem=rem-302+302 by dsimp [rem,rest]; omega] at accept
      obtain ⟨t,t',bound',change,memory,survive⟩ := accept_product p pid aid (rem-302) fn adder z s _ tail range sign accept
      exact ⟨_,t,t',by dsimp [rem,rest]; omega, by dsimp [rem,rest]; omega,bound',change,memory,survive⟩

end NativeProof.MatrixUpdate
