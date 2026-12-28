import EchoRecordCounter

/-! The ordered effects of all 23 non-return sites in echo::record.
    The post-state is exact, even on an initially unordered pair. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {g : Func} {r s x y : Int} {u : Store}

theorem updated (decl : known p) (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    StatsRefinement.Valid p 2 (recValue r s x y) := by
  apply (StatsRefinement.pair_iff (r := min (r+x) top) (s := min (s+y) (min (r+x) top)) decl).mpr
  have a := (StatsRefinement.range decl).mp hr
  have b := (StatsRefinement.range decl).mp hs
  have c := (StatsRefinement.range decl).mp hx
  have d := (StatsRefinement.range decl).mp hy
  simp only [StatsRefinement.range decl,top]
  omega

private theorem storeBoth (h : Local p g) (sp : Spans) (ok : Good p g u)
    (slot : u.locals[0]? = some (stats r s))
    (lhs : u.locals[8]? = some (word (inc r x)))
    (rhs : u.locals[17]? = some (word (sent s y (inc r x))))
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    ∃ t, Exec p g (writes sp) u t 2 ∧ Good p g t ∧
      t.locals[0]? = some (recValue r s x y) := by
  obtain ⟨_,_,_,wa,eqr⟩ := StatsRefinement.saturated h.stats hr hx
  obtain ⟨_,_,_,wb,eqs⟩ := StatsRefinement.saturated h.stats hs hy
  let a := inc r x
  let b := sent s y a
  have wb' : Word b := by
    change Word (if inc s y ≤ a then inc s y else a)
    split
    · exact wb
    · exact wa
  have new : recValue r s x y = stats a b := by
    have cap : a ≤ top := ((StatsRefinement.range h.stats).mp wa).2
    have eq : b = min (s+y) a := by
      dsimp only [b,sent,StatsRefinement.capSent]
      rw [eqs]
      change (if min (s+y) top ≤ a then min (s+y) top else a) = _
      split <;> omega
    unfold recValue
    rw [← eqr,eq]
  let v := put u 0 (stats a s)
  let w := put v 0 (stats a b)
  have decl : types[0]? = some (.Refined 2) := rfl
  have gv : Good p g v := ok.putAt h decl (statsFit h.stats wa hs) (statsFree _ _)
  have gw : Good p g w := gv.putAt h decl (statsFit h.stats wa wb') (statsFree _ _)
  have mid : v.locals[0]? = some (stats a s) := changed h ok decl _
  have last : w.locals[0]? = some (stats a b) := changed h gv decl _
  have unchanged : v.locals[17]? = some (word b) := (same (by decide : 0 ≠ 17)).trans rhs
  have first := (StatsRefinement.setReceived (r := r) (s := s) (x := a) h.stats slot).1
  have second := (StatsRefinement.setSent (r := a) (s := s) (x := b) h.stats mid).1
  rw [new]
  exact ⟨w,(writeOp (site := 21) (sp := sp 21) h lhs first gv).append
    (writeOp (site := 22) (sp := sp 22) h unchanged second gw),gw,last⟩

theorem localRun (h : Local p g) (sp : Spans) (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    ∃ t, Exec p g (prefixCode sp) (initial r s x y) t 23 ∧ Good p g t ∧
      t.locals[0]? = some (recValue r s x y) := by
  let u := initial r s x y
  have start : Good p g u := initialGood h hr hs hx hy
  have readR : ∀ t : Store, t.locals[0]? = u.locals[0]? → load t ⟨0,[.Field 0]⟩ = some (word r) :=
    fun _ eq => (StatsRefinement.readFields (l := layout) (r := r) (s := s) eq).1
  obtain ⟨v,left,gv,a,prev⟩ := counterRun h sp 0 start (a := 3) (arg := 1)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) readR rfl (by decide) hr hx
  have root : v.locals[0]? = some (stats r s) := prev 0 (by decide)
  have readS : ∀ t : Store, t.locals[0]? = v.locals[0]? → load t ⟨0,[.Field 1]⟩ = some (word s) :=
    fun _ eq => (StatsRefinement.readFields (l := layout) (r := r) (s := s) (eq.trans root)).2
  have delta : v.locals[2]? = some (word y) := prev 2 (by decide)
  obtain ⟨w,right,gw,b,more⟩ := counterRun h sp 8 gv (a := 9) (arg := 2)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) readS delta (by decide) hs hy
  have first : w.locals[8]? = some (word (inc r x)) := (more 8 (by decide)).trans a
  obtain ⟨z,cap,gz,result,keep⟩ := clampRun h sp gw b first
    (StatsRefinement.saturated h.stats hs hy).2.2.2.1 (StatsRefinement.saturated h.stats hr hx).2.2.2.1
  have old : z.locals[0]? = some (stats r s) :=
    (keep 0 (by decide)).trans ((more 0 (by decide)).trans root)
  obtain ⟨t,write,gt,last⟩ := storeBoth h sp gz old ((keep 8 (by decide)).trans first) result hr hs hx hy
  exact ⟨t,((left.append right).append cap).append write,gt,last⟩

end Makoto.S1.EchoLock.Record
