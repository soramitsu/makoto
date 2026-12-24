import LoanLoopsPaths

/-! A successful run really reaches the outer loop. Under each legal
schedule it reaches every declared rank from the input down to zero. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Lengths.SourceValues (Octet)

def outerBody (f : Fragment) := updated (lower f 7 .skip)
def afterLoop : Code := .seq (.run Loop.code.tail) (.seq (.stop (some 3)) .skip)

def Arrives (p : Schema.Program) (a : Recognize.Shape) (n : Nat) (r : Steps.Input)
    (o : Nat → Choice) (x : Nat) (s : Frame) (i : Nat) : Prop :=
  Control.Path (tick (machine p) o) (.enter (counter a.term) [] (argument n r.value) 0)
    (.enter (.loop Loop.code.head 4 (outerBody a.term)) [.block afterLoop] s i) ∧
  Contracts.number (s 2) = some x

variable {p : Schema.Program} {a : Recognize.Shape} {ds : List Entry}
  {f : Schema.Func} {body : Raw} {n : Nat} {r : Steps.Input} {o : Nat → Choice}

theorem starts (link : Interface p) (fit : n ≤ 255) : ∃ s i, Arrives p a n r o n s i := by
  have hn : Octet (n : Int) := ⟨Int.natCast_nonneg _,by omega⟩
  have right : actions (extent a.count) (.dispatch :: Loop.code.setup)
      (fun s => Contracts.number (s 2) = some n) (argument n r.value) :=
    ⟨r.a,r.b,r.c,r.d,⟨rfl,rfl⟩,.num .u8 n,rfl,⟨.Int .U8,rfl,rfl,hn⟩,
      ⟨by decide,.Int .U8,rfl,rfl,hn⟩,⟨by decide,.Int .U16,rfl,rfl,by decide⟩,rfl⟩
  obtain ⟨s,ran,rank⟩ := live link right (o 0)
  let loop := Control.Tree.loop Loop.code.head 4 (outerBody a.term)
  let rest : Stack := [.block (.seq loop afterLoop)]
  have call : tick (machine p) o
      (.enter (.run (.dispatch :: Loop.code.setup)) rest (argument n r.value) 0) =
      some (.unwind (proceed s 1) rest) := by simp [tick,ran]
  exact ⟨s,1,.next rfl (.next call (.next rfl (.next rfl (.done _)))),rank⟩

theorem rank_eq {d : Entry} {s : Frame} {m : Nat}
    (slot : d.slot = 4) (seen : Contracts.At d.stated s m) :
    Contracts.number (s 2) = some m := by
  simpa [Entry.stated,expected,slot,CoreVC.eval,scalarState] using seen.2.1

theorem visits (legal : Measured p a ds f body) (fit : n ≤ 255)
    {x : Nat} {s : Frame} {i : Nat} (entry : Arrives p a n r o x s i) :
    ∃ d ∈ ds, d.slot = 4 ∧ Located d body ∧ Contracts.At d.stated s x ∧
      (if x = 0 then ∃ t, Contracts.At d.stated t 0 ∧
        tick (machine p) o (.enter (.loop Loop.code.head 4 (outerBody a.term))
          [.block afterLoop] s i) = some (.unwind (proceed t (i+1)) [.block afterLoop])
      else ∃ t j, Arrives p a n r o (x-1) t j) := by
  obtain ⟨d,mem,slot,loc,_,_,_,m,t,c,before,_,_,guarded,result⟩ :=
    legal n fit r o _ _ _ _ _ _ entry.1
  have eq : m = x := by
    have h := Option.some.inj ((rank_eq slot before).symm.trans entry.2)
    omega
  subst m
  refine ⟨d,mem,slot,loc,before,?_⟩
  cases c
  · obtain ⟨_,zero,end_⟩ := result
    rw [slot] at end_
    subst x
    exact ⟨t,guarded,end_⟩
  · obtain ⟨begin_,u,⟨labels,post⟩,_,exec,_,restart⟩ := result
    have again : back u.label = true := by simpa [branches,slot] using labels
    have final := restart again
    rw [slot] at begin_ exec final
    rw [if_pos again] at post
    obtain ⟨v,lt,next,after⟩ := post
    rw [if_neg (by omega : x ≠ 0)]
    refine ⟨u.state,u.cursor,entry.1.thenDo (.next begin_ (exec.thenDo (.one final))),?_⟩
    rw [rank_eq slot after,show x-1 = v by omega]

def Covers (p : Schema.Program) (a : Recognize.Shape) (ds : List Entry) (body : Raw) :=
  ∀ n : Nat, n ≤ 255 → ∀ (r : Steps.Input) (o : Nat → Choice) (x : Nat), x ≤ n →
    ∃ s i, Arrives p a n r o x s i ∧ ∃ d ∈ ds, d.slot = 4 ∧ Located d body ∧
      Contracts.At d.stated s x ∧ (x = 0 → ∃ t, Contracts.At d.stated t 0 ∧
        tick (machine p) o (.enter (.loop Loop.code.head 4 (outerBody a.term))
          [.block afterLoop] s i) = some (.unwind (proceed t (i+1)) [.block afterLoop]))

theorem all_ranks (link : Interface p) (legal : Measured p a ds f body) :
    Covers p a ds body := by
  intro n fit r o x bounded
  have arrives (y budget : Nat) (sum : y + budget = n) : ∃ s i, Arrives p a n r o y s i := by
    induction budget generalizing y with
    | zero =>
      rw [Nat.add_zero] at sum
      subst y
      exact starts link fit
    | succ budget ih =>
      obtain ⟨s,i,h⟩ := ih (y+1) (by omega)
      obtain ⟨_,_,_,_,_,step⟩ := visits legal fit h
      simpa using step
  obtain ⟨s,i,h⟩ := arrives x (n-x) (by omega)
  obtain ⟨d,mem,eq,loc,rank,step⟩ := visits legal fit h
  exact ⟨s,i,h,d,mem,eq,loc,rank,fun zero => by rw [if_pos zero] at step; exact step⟩

#print axioms starts
#print axioms visits
#print axioms all_ranks
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
