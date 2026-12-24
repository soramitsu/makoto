import LoanInnerDispatch

/-! At every reachable prefix of the scalar counter, its sequence of
returns determines the exact pattern of actual internal loan events.
The witness for positive inputs exhibits the first return’s trace. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

def predicted (a : Machine.Config) : Nat → Option (Machine.Config × List View)
  | 0 => some (a,[])
  | k+1 => do
    let (pre,old) ← predicted a k
    let (l,answer) ← Machine.step prog pre
    return (answer,old ++ expected l)

variable {n : Int} {x y u v : Row} {t : Bridge.State} {j : Nat} {w : Frame}

theorem at_prefix (h : Combined.Paired n x y u v t j w) {k : Nat} {c : Config}
    (path : Prefix prog (atIndex 1) Dispatch.route (Combined.start n x y u v) k c) :
    ∃ es, SafeTrace (atIndex 1) es ∧
      predicted (Dispatch.procedureStart n) k = some (c.scalar,es.map view) ∧
      ∀ choose, Permitted choose →
        run prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) k =
          some (Vacancy.physical c,es) := by
  induction path with
  | nil => exact ⟨[],by simp [SafeTrace],rfl,fun _ _ => rfl⟩
  | @snoc k prev current label order before allowed st ih =>
    obtain ⟨old,safe,seen,oldRun⟩ := ih
    have verified := Total.every h before allowed st
    obtain ⟨es,ok,layout,_,ran⟩ := step_layout verified
    refine ⟨old ++ es,?_,?_,fun choose legal => ?_⟩
    · intro e mem
      rcases List.mem_append.mp mem with l | r
      · exact safe e l
      exact ok e r
    · simp [predicted,seen,verified.scalar,layout]
    simp [run,oldRun choose legal,ran _ (legal k)]

def PrefixResult (n : Int) (x y u v : Row) (k : Nat) : Prop :=
  ∃ c es, Vacancy.Vacant c ∧ SafeTrace (atIndex 1) es ∧
    predicted (Dispatch.procedureStart n) k = some (c.scalar,es.map view) ∧
    ∀ choose, Permitted choose →
      run prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) k = some (c,es) ∧
      Vacancy.execute prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) k = some c

theorem prefixes (h : Combined.Paired n x y u v t j w) (k : Nat) (early : k ≤ j) :
    PrefixResult n x y u v k := by
  obtain ⟨c,path⟩ := earlier (Total.complete h) early
  obtain ⟨es,safe,seen,ran⟩ := at_prefix h path
  refine ⟨Vacancy.physical c,es,?_,safe,seen,fun choose legal => ⟨ran choose legal,?_⟩⟩
  · exact Vacancy.empty _
  rw [Combined.start,Vacancy.follows h legal,Total.repeat h legal path]
  rfl

def Reached (n : Int) (x y u v : Row) : Prop :=
  ∃ k, ∃ c b : Config, ∃ e : Entry.Event, ∃ old es, k < 16 ∧ SafeTrace (atIndex 1) es ∧ es.map view = pattern ∧
    Updated (.pop e) c.memory es ∧ e.target = 6 ∧ e.args = [n] ∧ e.value = n-1 ∧
    ∀ choose, Permitted choose →
      run prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) k = some (c,old) ∧
      next prog (atIndex 1) Dispatch.route (choose k) c = some (.pop e,b,es) ∧
      run prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) (k+1) =
        some (b,old ++ es)

theorem reached (h : Combined.Paired n x y u v t j w) (dom : 0 < n ∧ n ≤ 255) :
    Reached n x y u v := by
  obtain ⟨k,b,e,d,early,path,st,args⟩ := Combined.extract (Combined.first dom) .nil
  obtain ⟨mem,ran,prev⟩ := Total.realizes h (fun _ => ordinary) path
  rcases (Total.progress h _ _ prev).2.2 with ⟨_,terminal,_⟩ | ⟨_,l,z,verified⟩
  · cases terminal
    contradiction
  have label := (Prod.mk.inj (Option.some.inj (st.symm.trans verified.scalar))).1
  subst l
  obtain ⟨target,q,actual,_,val⟩ := Combined.reached prev verified
  cases List.cons.inj (args.symm.trans actual) |>.1
  obtain ⟨old,_,_,before⟩ := at_prefix h prev
  obtain ⟨events,safe,shape,data,observed⟩ := step_layout verified
  refine ⟨k,Vacancy.physical ⟨b,mem⟩,Vacancy.physical z,e,old,events,early,safe,shape,data,target,args,val,
    fun choose legal => ⟨before choose legal,observed _ (legal k),?_⟩⟩
  simp [run,before choose legal,observed _ (legal k)]

theorem count (n : Int) (dom : 0 ≤ n ∧ n ≤ 255) (x y u v : Row) :
    ∃ t j w es, CoreVC.Calls.Answer CoreVC.Native.Example.CheckedMixed.count decl [n] t n ∧
      Combined.Paired n x y u v t j w ∧
      (∀ k ≤ j, PrefixResult n x y u v k) ∧
      (0 < n → Reached n x y u v) ∧
      SafeTrace (atIndex 1) es ∧
      ∀ choose, Permitted choose →
        run prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) j =
          some (last (Dispatch.input x y u v) t w,es) ∧
        ∀ k > j, run prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) k = none := by
  obtain ⟨t,j,w,answer,h,_,_⟩ := Vacancy.count n dom x y u v
  obtain ⟨es,safe,done⟩ := complete covered h
  exact ⟨t,j,w,es,answer,h,prefixes h,fun pos => reached h ⟨pos,dom.2⟩,safe,done⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner
