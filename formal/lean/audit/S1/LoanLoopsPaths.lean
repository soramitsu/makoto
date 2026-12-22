import LoanLoopsSource
import LoanLoopsOuter

/-! Check each actual loop entry, then follow the guard and a complete
iteration with its real continuation. An active loop must have a body
result. The matching result is unique for the detached body. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def Returned (d : Entry) (n : Nat) (r : Done Frame Value) : Prop :=
  branches d.slot r.label ∧
  if back r.label then
    ∃ m : Nat, m < n ∧ m + 1 = n ∧ Contracts.At d.stated r.state m
  else Contracts.At d.stated r.state n

def Iteration (p : Schema.Program) (o : Nat → Choice) (d : Entry) (h : List Loop.Op)
    (b : Code) (k : Stack) (t : Frame) (i n : Nat) : Prop :=
  let m := machine p
  let rest := Cont.restart h d.slot b :: k
  ∃ r : Done Frame Value, Returned d n r ∧
    (∃ bound, ∀ f, bound ≤ f → Control.eval m o f b t (i+1) = some r) ∧
    Control.Path (tick m o) (.enter b rest t (i+1)) (.unwind r rest) ∧
    (∀ result, Control.Path (tick m o) (.enter b [] t (i+1)) (.unwind result []) →
      result = r) ∧
    (back r.label = true → tick m o (.unwind r rest) =
      some (.enter (.loop h d.slot b) k r.state r.cursor))

def AtLoop (p : Schema.Program) (o : Nat → Choice) (d : Entry) (h : List Loop.Op)
    (b : Code) (k : Stack) (s : Frame) (i : Nat) : Prop :=
  let m := machine p
  let z := Control.Config.enter (.loop h d.slot b) k s i
  ∃ (n : Nat) (t : Frame) (c : Bool), Contracts.At d.stated s n ∧
    m.run (o i) h s = some t ∧ m.test d.slot t = some c ∧ Contracts.At d.stated t n ∧
    if c then
      tick m o z = some (.enter b (.restart h d.slot b :: k) t (i+1)) ∧
        Iteration p o d h b k t i n
    else
      d.slot = 4 ∧ n = 0 ∧ tick m o z = some (.unwind (proceed t (i+1)) k)

variable {p : Schema.Program} {o : Nat → Choice} {d : Entry} {h : List Loop.Op} {b : Code}
  {k : Stack} {l : Layout} {s t : Frame} {i n : Nat} {q : Goal}

theorem returns_same {r v : Done Frame Value}
    (ran : Control.Path (tick (machine p) o) (.enter b [] t i) (.unwind r []))
    (other : Control.Path (tick (machine p) o) (.enter b [] t i) (.unwind v [])) : v = r := by
  have path := ran.resume rfl other
  cases path with
  | done => rfl
  | next h _ => contradiction

theorem iteration (link : Interface p) {inv : Nat → Frame → Prop}
    (observe : ∀ m u, inv m u → Seen d.slot m u)
    (active : condition l b (leave d.slot n q inv) t) : Iteration p o d h b k t i n := by
  have pre := operational (q' := leave d.slot n q inv) link active (fun _ _ h => h)
  obtain ⟨r,post,bound,exec⟩ := Control.sound (o := o) (i := i+1) pre
  have run := exec bound (Nat.le_refl _)
  refine ⟨r,⟨post.1.2.2,?_⟩,⟨bound,exec⟩,simulation _ run,
    fun _ other => returns_same (simulation [] run) other,?_⟩
  · split
    next again =>
      have result : ∃ m, m < n ∧ inv m r.state := by
        have x := post.2
        cases label : r.label with
        | normal => rw [label] at x; exact x
        | jump a depth =>
          rw [label] at x again
          cases a <;> cases depth <;> first | contradiction | exact x
        | ret _ => rw [label] at again; contradiction
      obtain ⟨m,lt,h⟩ := result
      have previous := (post.1.2.1 again).2.1
      have now := (observe m r.state h).2.1
      have eq := Option.some.inj (previous.symm.trans now)
      exact ⟨m,lt,by omega,observe m r.state h⟩
    next stop => exact post.1.1 (Bool.eq_false_iff.mpr stop)
  · rcases r with ⟨e,u,j⟩
    cases e with
    | normal => exact fun _ => rfl
    | ret _ => intro h; contradiction
    | jump a depth =>
      cases a <;> cases depth <;> intro h <;> first | contradiction | rfl

theorem boundary (link : Interface p)
    (ok : condition l (.loop h d.slot b) q s) : AtLoop p o d h b k s i := by
  obtain ⟨inv,⟨n,init⟩,observe,step⟩ := ok
  obtain ⟨t,ran,c,test,seen,after⟩ := live link (step n s init) (o i)
  have flag := test_eq (p := p) test
  refine ⟨n,t,c,observe n s init,ran,flag,seen,?_⟩
  cases c
  · exact ⟨after.1,after.2.1,by simp [tick,ran,flag]⟩
  · exact ⟨by simp [tick,ran,flag],iteration link observe after⟩

def Measured (p : Schema.Program) (a : Recognize.Shape) (ds : List Entry)
    (f : Schema.Func) (body : Raw) : Prop :=
  ∀ n : Nat, n ≤ 255 → ∀ (r : Steps.Input) (o : Nat → Choice)
    (h : List Loop.Op) (j : Nat) (b : Code) (k : Stack) (s : Frame) (i : Nat),
    Control.Path (tick (machine p) o) (.enter (counter a.term) [] (argument n r.value) 0)
      (.enter (.loop h j b) k s i) →
      ∃ d ∈ ds, d.slot = j ∧ Located d body ∧ d.stated ∈ ds.map Entry.stated ∧
        CoreVC.prop f false false d.assertion.prop = some d.stated.invariant ∧
        CoreVC.formula f false false 128 d.rank = some (.math,d.stated.decreases) ∧
        AtLoop p o d h b k s i

theorem measured {a : Recognize.Shape} {ds : List Entry} {f : Schema.Func} {body : Raw}
    (accepted : Recognize.recognize p = some a) (source : Source p a ds f body) :
    Measured p a ds f body := by
  obtain ⟨_,link,_,test⟩ := (Recognize.recognize_iff p a).mp accepted
  intro n fit r o h j b k s i path
  have start := typed a.term (Infer.exact_test.mp test).room (Infer.generate link test) fit r
  obtain ⟨q,ok,_⟩ := reached link (l := extent a.count)
    (show Holds _ (.enter (counter a.term) [] (argument n r.value) 0) from
      ⟨_,start,.done _⟩) path
  have mem := origin path
  rw [← source.binders] at mem
  obtain ⟨d,exists_,eq⟩ := List.mem_map.mp mem
  obtain ⟨read,rank⟩ := expanded (source.origins d exists_)
  refine ⟨d,exists_,eq,location source.names exists_,List.mem_map_of_mem exists_,read,rank,?_⟩
  subst j
  exact boundary link ok

#print axioms iteration
#print axioms boundary
#print axioms measured
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
