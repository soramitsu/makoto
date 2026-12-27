import EchoRecordCall
import EchoRecordShape

/-! The window machine executes both returns and publishes exactly the
    saturating result. Arbitrary sequences of accepted lock requests
    preserve the declared refinement on the same mutex. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {t : Store}
  {r s x y : Int} {v : V} {b : Budget} {n ticks : Nat}

theorem window (h : Shape p f g fp gp)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n) :
    ∃ out, Calls.enter p 13 [stats r s,word x,word y] b n = .success out ∧
      out.value = Full.unit ∧ out.memory.live.store.locals[0]? = some (recValue r s x y) := by
  let c : Config Window := ⟨Raw.start machine 13 (closureCode fp),[],0⟩
  have start : beginAt machine p 13 = some c := by simp [beginAt,h.root,h.rootCode,c]
  have boot : Calls.boot f 13 (store (stats r s) x y) b = outer (stats r s) x y b := by
    simp only [Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,h.rootParams]
    rfl
  have sim := simulates (cur := machine) (m := Calls.engine) (p := p) (f := f) (b := b)
    n c (outer (stats r s) x y b)
  have same : erase machine c = ⟨Raw.start source 13 (closureCode fp),[],0⟩ := by
    simp [erase,c,eraseStart]
  obtain ⟨out,done,ret,slot⟩ := execute h hr hs hx hy depth steps fuel
  rw [same,done] at sim
  simp only [Calls.enter,show ¬ b.depth = 0 by omega,ite_false,start,h.root,
    startStore h hr hs hx hy,boot]
  cases ran : drive machine Calls.engine p f b n c (outer (stats r s) x y b) with
  | rejected => rw [ran] at sim; contradiction
  | success a =>
    rw [ran] at sim
    cases sim
    exact ⟨a,rfl,ret,slot⟩

variable {q : Request} {stmt : Stmt} {u : EchoLock.Frame}
  {m : Machine} {model : Model} {cell : CellId} {before after : Pool} {qs : List Request}

theorem numbers (ok : capture p stmt u = some q) :
    ∃ x y, q.got = word x ∧ q.put = word y ∧ Word x ∧ Word y := by
  obtain ⟨_,_,_,_,_,_,first,second⟩ := captured ok
  have one (v : V) (valid : fits p false 64 (.Int .U64) v = true) :
      ∃ x, v = word x ∧ Word x := by
    cases Static.fitsHas valid with
    | gap bad => contradiction
    | number valid => exact ⟨_,rfl,valid⟩
  obtain ⟨x,left,hx⟩ := one _ first
  obtain ⟨y,right,hy⟩ := one _ second
  exact ⟨x,y,left,right,hx,hy⟩

theorem changes (h : Shape p f g fp gp) (got : q.got = word x) (put : q.put = word y)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n) :
    run p b n q (stats r s) = .ok (recValue r s x y,Full.unit) ∧
      StatsRefinement.Valid p 2 (recValue r s x y) := by
  obtain ⟨out,ran,ret,slot⟩ := window h hr hs hx hy depth steps fuel
  exact ⟨by simp only [run,arguments,got,put,ran,slot,ret],updated h.stats hr hs hx hy⟩

theorem maintains (h : Shape p f g fp gp) (ok : capture p stmt u = some q)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n) :
    Preserves p b n q := by
  obtain ⟨x,y,got,put,hx,hy⟩ := numbers ok
  intro old valid
  obtain ⟨r,s,rfl,hr,hs,_⟩ :=
    (StatsRefinement.valid_iff h.stats).mp ((invariant h.stats old).mp valid)
  obtain ⟨ran,good⟩ := changes h got put hr hs hx hy depth steps fuel
  exact ⟨_,_,ran,(invariant h.stats _).mpr good⟩

theorem every (h : Shape p f g fp gp) (trace : Trace m model p b n stmt cell before qs after)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n) :
    ∀ q ∈ qs, Preserves p b n q := by
  induction trace with
  | empty => simp
  | push _ _ _ ok _ _ ih =>
    intro q mem
    rcases List.mem_append.mp mem with earlier|last
    · exact ih q earlier
    · cases List.mem_singleton.mp last
      exact maintains h ok depth steps fuel

def checkBytes (bs : List UInt8) : Bool :=
  (EchoLock.decode bs).any recognized

theorem soundFromBytes {bs : List UInt8} (ok : checkBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧
      ∀ (b : Budget) (n : Nat), 2 ≤ b.depth → 26 ≤ b.steps → 26 ≤ n →
      (∀ stmt u q, capture p stmt u = some q → Preserves p b n q) ∧
      ∀ (m : Machine) model stmt cell before qs after old,
        Trace m model p b n stmt cell before qs after →
        before.cells.read cell = some ⟨.mutex,2,old⟩ → StatsRefinement.Valid p 2 old →
        ∃ v, after.cells.read cell = some ⟨.mutex,2,v⟩ ∧ StatsRefinement.Valid p 2 v := by
  rw [checkBytes,decodeExact,Option.any_eq_true] at ok
  obtain ⟨p,read,yes⟩ := ok
  obtain ⟨f,g,fp,gp,h⟩ := structural yes
  refine ⟨p,uniqueAt read,?_⟩
  intro b n depth steps fuel
  refine ⟨fun _ _ _ hit => maintains h hit depth steps fuel,?_⟩
  intro m model stmt cell before qs after old trace found valid
  exact preserved h.stats trace found valid (every h trace depth steps fuel)

end Makoto.S1.EchoLock.Record
