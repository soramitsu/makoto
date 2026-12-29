import DataCallGuardOrdinary

/-! Preservation across every ordinary step. Carry unequal indices
    through local computations whose inputs leave the store intact. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {sites : List Site} {u : Stage} {x : Stmt} {f : Func}
  {c z : Config Window} {b : Budget} {s t : State} {d : Change}
  {k : Spine Window} {next : Window} {n : Nat}

theorem readOnly {m u : Store} {v : Value} {a : Operand}
    (safe : reads a = true) (ok : readOperand m a = some (v,u)) : u = m := by
  cases a with
  | Copy => exact (copied ok).1
  | Const =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    exact ok.choose_spec.2.2.symm
  | Move => contradiction

theorem computes {m u : Store} {v : Value} {r : Rvalue}
    (safe : unchanged r = true) (ok : compute m r = .ok (v,u)) : u = m := by
  cases r <;> try contradiction
  case Use | Coerce =>
    exact readOnly safe (mustOk.mp ok)
  case Unary =>
    simp only [compute,bindOk,mustOk,pureOk,Prod.exists,Prod.mk.injEq] at ok
    obtain ⟨_,_,got,_,_,rfl,rfl⟩ := ok
    exact readOnly safe got
  case Binary =>
    simp only [unchanged,Bool.and_eq_true] at safe
    simp only [compute,bindOk,mustOk,pureOk,Prod.exists,Prod.mk.injEq] at ok
    obtain ⟨_,_,got,_,_,second,_,_,rfl,rfl⟩ := ok
    exact (readOnly safe.2 second).trans (readOnly safe.1 got)
  all_goals
    simp only [compute,bindOk,mustOk,reqOk,pureOk,Prod.mk.injEq] at ok
    grind

theorem preserved {i j h : Nat} {r : Rvalue} (active : Distinct s.live.store i j)
    (left : i ≠ h) (right : j ≠ h) (stable : unchanged r = true)
    (ok : perform p s (.Let h r) = .ok d) :
    d.advice = {} ∧ Distinct d.data.live.store i j := by
  simp only [perform,inside,Full.perform,bindOk,mustOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,⟨_,_,read,_,put,rfl⟩,rfl⟩ := ok
  have same := computes stable read
  cases same
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have wrote := (assignSlot put).2
  obtain ⟨x,y,first,second,both⟩ := active
  exact ⟨rfl,x,y,(Static.slotNe wrote left).trans first,(Static.slotNe wrote right).trans second,both⟩

theorem paid (all : All p sites) (code : Code p sites c.live.fid u (x::machine.rest next))
    (active : Active s.live.store u) (tail : Stack p sites c.live.fid k) (saved : Saved p sites c)
    (ok : perform p s x.kind = .ok d) :
    InvAt p sites (act machine b
      {c with live := {c.live with stack := .block next :: k, waited := false}, ticks := c.ticks+1}
      (plan p d.advice x)).state d.data.live.store := by
  cases code with
  | ordinary _ below later =>
    exact acting (cons.mpr ⟨later,tail⟩) saved (planned all below)
  | keep left right stable later =>
    obtain ⟨advice,same⟩ := preserved active left right stable ok
    rw [advice]
    exact ⟨⟨⟨_,later,same⟩,tail⟩,saved⟩
  | carry stable _ _ later =>
    obtain ⟨proceed,same⟩ := carried active stable ok
    simp only [plan,proceed]
    exact ⟨⟨⟨_,later,same⟩,tail⟩,saved⟩
  | guarded _ _ later =>
    exact acting (cons.mpr ⟨later,tail⟩) saved (invoking all)
  | letCompare left right later =>
    obtain ⟨advice,test⟩ := compared left right ok
    rw [advice]
    exact ⟨⟨⟨_,later,test⟩,tail⟩,saved⟩
  | @split positive _ _ _ _ _ _ _ _ pass fail later =>
    obtain ⟨flag,advice,slot,unchanged⟩ := branch ok
    rw [advice,unchanged]
    simp only [Active] at active
    cases positive <;> cases flag
    · exact ⟨⟨⟨_,pass,active slot⟩,cons.mpr ⟨later,tail⟩⟩,saved⟩
    · exact ⟨⟨⟨_,fail,trivial⟩,cons.mpr ⟨later,tail⟩⟩,saved⟩
    · exact ⟨⟨⟨_,fail,trivial⟩,cons.mpr ⟨later,tail⟩⟩,saved⟩
    · exact ⟨⟨⟨_,pass,active slot⟩,cons.mpr ⟨later,tail⟩⟩,saved⟩

theorem advance (all : All p sites) (prior : InvAt p sites c s.live.store)
    (go : Go machine engine p f b c s d) :
    InvAt p sites (step machine p b d.advice c).state d.data.live.store := by
  obtain ⟨cur,saved⟩ := prior
  have ok := go.1
  have ran := go.2.2.1
  match top : c.live.stack with
  | [] =>
    rw [top] at ok
    contradiction
  | .block w::k =>
    rw [top] at cur
    obtain ⟨⟨u,code,active⟩,tail⟩ := cur
    simp only [step,top,dispatch] at ran ⊢
    simp only [top,effectAt] at ok
    cases found : machine.fetch w with
    | none => exact ⟨safe tail,saved⟩
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at ran ok
      rw [fetched found] at code
      simp only [fetch] at ran ⊢
      split at ran
      · contradiction
      · rename_i wait
        rw [if_neg wait]
        split at ran
        · contradiction
        · rename_i ticks
          rw [if_neg ticks]
          exact paid all code active tail saved ok
  | .loop l q first::k =>
    have same : InvAt p sites c d.data.live.store := ⟨safe (by rw [top] at cur ⊢; exact cur),saved⟩
    rw [top] at cur
    obtain ⟨seen,rest⟩ := cons.mp cur
    simp only [Plain] at seen
    simp only [step,top,dispatch]
    cases q <;> simp only [phaseStep]
    case top =>
      split
      · exact same
      · exact ⟨safe (cons.mpr ⟨seen.1,cons.mpr ⟨seen,rest⟩⟩),saved⟩
    case head =>
      split
      · exact same
      · split
        · exact ⟨safe (cons.mpr ⟨seen.2,cons.mpr ⟨seen,rest⟩⟩),saved⟩
        · exact ⟨safe rest,saved⟩
    case body => exact ⟨safe (cons.mpr ⟨seen,rest⟩),saved⟩

theorem along (all : All p sites) (prior : InvAt p sites c t.live.store)
    (path : Live machine engine p f b n c t z s) : InvAt p sites z s.live.store := by
  induction path with
  | here => exact prior
  | more go _ ih => exact ih (advance all prior go)

theorem trace {fid : Nat} {args : List Value} {m : Store} {input : Oracle}
    (all : All p sites) (begins : Begins p fid args b f c m)
    (path : Live machine engine p f b n c (boot f fid m b input) z s) :
    InvAt p sites z s.live.store := by
  have first := begins.2.2.1
  simp only [beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at first
  obtain ⟨g,here,code,body,rfl⟩ := first
  exact along all ⟨safe (opened (all _ _ _ here body)),by simp [Saved]⟩ path

#print axioms preserved
#print axioms paid
#print axioms advance
#print axioms trace
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
