import LoanInner

/-! Agreement includes failure at insufficient depth. Every successful
depth gives the same result as the existing interpreter and the same
event sequence under any two permitted orders. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner
open Sequence (Orders Block)
set_option autoImplicit false
set_option maxHeartbeats 10000000

def Agrees (d : Sequence.Env) (logical : Option Frame) (left right : Result) :=
  match logical with
  | none => left = none ∧ right = none
  | some t => ∃ es, left = some (t,es) ∧ right = some (t,es) ∧
      ∀ e ∈ es, ValidEvent d e

variable {d : Sequence.Env} {i depth : Nat} {f g : Proc} {p : Mixed.Plan}
  {s t : Frame} {block : Block} {left right : Orders}

private theorem walked (covered : Sequence.Covers d)
    (l : Sequence.Allowed left) (r : Sequence.Allowed right)
    (sub : ∀ id child, d.lookup id = some child → ∀ arg, Starts d.toWorld child arg →
      Agrees d (Sequence.simulate d left depth id arg)
        (simulate d left depth id arg) (simulate d right depth id arg))
    (caller : d.lookup i = some f) (valid : Valid d.types f.slots s)
    (ok : Sequence.conditions d i f block s) :
    Agrees d (Sequence.walk (Sequence.simulate d left depth) left i block s)
      (walk (simulate d left depth) left i block s)
      (walk (simulate d right depth) right i block s) := by
  induction block generalizing s with
  | done xs =>
    cases ran : Regions.Core.run i xs s <;> simp [walk,Sequence.walk,ran,Agrees]
  | call xs site p rest ih =>
    obtain ⟨saved,child,before,target,accept,tail⟩ := ok
    obtain ⟨ran,typed,_⟩ := scanned valid before i
    obtain ⟨rank,check,protect,modes,entry⟩ := Sequence.prepared typed accept
    have same := sub p.id child target _ entry
    simp only [Sequence.walk,walk,stage,ran,check.bindings.1,bind,Option.bind_some,pure]
    cases called : Sequence.simulate d left depth p.id (arguments p saved) with
    | none =>
      rw [called] at same
      simp only [Agrees] at same
      rw [same.1,same.2]
      exact ⟨rfl,rfl⟩
    | some out =>
      rw [called] at same
      obtain ⟨events,first,second,inside⟩ := same
      obtain ⟨_,expected,final,_,_,_,unique⟩ :=
        Sequence.conclude (Sequence.allGoals covered) target entry
      cases unique _ _ _ l called
      obtain ⟨u,after,_,back⟩ :=
        respond check typed protect final.typed (final.returns.reindex modes)
      have event := valid_event (site := site) caller target rank check entry modes final back
      have ls := event.writes _ (l i site p.loans)
      have rs := event.writes _ (r i site p.loans)
      dsimp only at ls rs
      simp only [first,second,Option.bind_some,ls,rs,back.orders _ (l i site p.loans)]
      have next := ih after (tail u (Sequence.predicted target final back))
      cases done : Sequence.walk (Sequence.simulate d left depth) left i rest u with
      | none =>
        rw [done] at next
        simp only [Agrees] at next
        rw [next.1,next.2]
        exact ⟨rfl,rfl⟩
      | some answer =>
        rw [done] at next
        obtain ⟨more,le,re,good⟩ := next
        rw [le,re]
        refine ⟨_,rfl,rfl,?_⟩
        intro e member
        simp only [List.mem_cons,List.mem_append] at member
        rcases member with (rfl|inner)|later
        · exact event
        · exact inside e inner
        exact good e later

theorem agrees (covered : Sequence.Covers d) (l : Sequence.Allowed left)
    (r : Sequence.Allowed right) (depth : Nat) (link : d.lookup i = some f)
    (start : Starts d.toWorld f s) :
    Agrees d (Sequence.simulate d left depth i s) (simulate d left depth i s)
      (simulate d right depth i s) := by
  induction depth generalizing i f s with
  | zero => exact ⟨rfl,rfl⟩
  | succ depth ih =>
    simp only [Sequence.simulate,simulate,link,bind,Option.bind_some]
    exact walked covered l r (fun _ _ seen _ => ih seen) link start.valid (covered i f link _ start)

theorem projected (covered : Sequence.Covers d) (ok : Sequence.Allowed left)
    (depth : Nat) (link : d.lookup i = some f) (start : Starts d.toWorld f s) :
    (simulate d left depth i s).map Prod.fst = Sequence.simulate d left depth i s := by
  have same := agrees covered ok ok depth link start
  cases ran : Sequence.simulate d left depth i s with
  | none =>
    rw [ran] at same
    simp only [Agrees] at same
    rw [same.1]; rfl
  | some answer =>
    rw [ran] at same
    obtain ⟨_,eq,_⟩ := same
    rw [eq]; rfl

theorem success (covered : Sequence.Covers d) (link : d.lookup i = some f)
    (start : Starts d.toWorld f s) (enough : d.rank i < depth) :
    ∃ t events, Sequence.Final d i f s t ∧ (∀ e ∈ events, ValidEvent d e) ∧
      ∀ order, Sequence.Allowed order → simulate d order depth i s = some (t,events) := by
  obtain ⟨_,t,final,_,_,runs,_⟩ := Sequence.conclude (Sequence.allGoals covered) link start
  have called := runs depth enough Sequence.plain Sequence.ordinary
  have same := agrees covered Sequence.ordinary Sequence.ordinary depth link start
  rw [called] at same
  obtain ⟨events,seen,_,good⟩ := same
  refine ⟨t,events,final,good,fun order allowed => ?_⟩
  have again := agrees covered Sequence.ordinary allowed depth link start
  rw [called] at again
  obtain ⟨other,first,second,_⟩ := again
  cases Option.some.inj (first.symm.trans seen)
  exact second

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner
