import DataBytes
import DataCallRun

/-! One function of a program. The static check and the obligations concern the
    function that runs. The rest of the program may call, borrow, slice or use
    vectors, and the static check may refuse it. The last theorems are about
    the machine that runs those programs. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {p : Program} {f : Func} {args : List Value} {gs : List Obligation} {b : Budget} {n fid : Nat}
variable {bytes : List UInt8} {code : Block}

theorem opensAlone (fine : Static.function p f = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (depth : 0 < b.depth) :
    Begins p fid args b f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) ∧ (Static.Closed p f ∧ ∀ q ∈ f.params, q.mode ≠ .RefMut) ∧
      Static.Inv p f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) ∧ typed p f (loaded f args) = true := by
  have first : beginAt machine p fid = some ⟨Raw.start machine fid code,[],0⟩ := by simp [beginAt,index,body]
  obtain ⟨c,s,begins,_⟩ := Static.begun fine index body good depth
  have eq := begins.2.2.1
  rw [first] at eq; cases eq
  have start' := begins.2.2.2.2
  obtain ⟨_,_,shape,_⟩ := initialized start'
  rw [Static.ready fine good] at start'; cases start'
  exact ⟨begins,⟨Static.closedOf fine,valuesOf fine⟩,Static.entered fine begins,shape⟩

/-- `safe` with a premise about the function that runs, not the program. -/
theorem safeAlone (fine : Static.function p f = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    Clean (Promises p f args) (enter p fid args b n) := by
  rcases Nat.eq_zero_or_pos b.depth with zero | depth
  · simp [enter,zero,Clean]
  · obtain ⟨begins,closed,inv,shape⟩ := opensAlone fine index body good depth
    rw [starts begins]
    exact runs (partly closed.1 closed.2 (Promises p f args) b) made body (fun g m kind => valid g m (by simpa [partly] using kind))
      (by simp [partly]) (suits good) pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial) shape rfl _ rfl inv

/-- `total` with a premise about the function that runs, not the program. -/
theorem totalAlone (fine : Static.function p f = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.Valid p) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, enter p fid args b n = .success out ∧ Promises p f args out.memory out.value := by
  obtain ⟨_,closed,inv,shape⟩ := opensAlone (b := ⟨0,1⟩) fine index body good (by simp)
  obtain ⟨m,halts⟩ := runs (n := 0) (wholly closed.1 closed.2 (Promises p f args)) made body (fun g m _ => valid g m) (fun _ => finite) (suits good)
    pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial) shape rfl ⟨Raw.start machine fid code,[],0⟩ rfl inv
  refine ⟨m,fun b depth enough n fuel => ?_⟩
  obtain ⟨begins,_⟩ := opensAlone (b := b) fine index body good depth
  obtain ⟨out,done,post⟩ := halts b (by simpa using enough) n fuel
  exact ⟨out,by rw [starts begins,done],post⟩

/-- A run on the machine with calls, loans, slices and vectors returns with the
    postconditions of the function or exhausts its budget. -/
theorem fromBytesCalls (read : decode bytes = some p) (fine : Static.function p f = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, Calls.entry bytes fid args b n = .success out ∧ Promises p f args out.memory.live.store out.value) ∨
      ∃ i ticks, Calls.entry bytes fid args b n = .rejected .limit i ticks := by
  have same : entry bytes fid args b n = enter p fid args b n := by simp [entry,read]
  have all := safeAlone (b := b) (n := n) fine index body made valid good pre
  cases result : enter p fid args b n with
  | rejected why i ticks =>
    rw [result] at all
    have all : why = .limit := all
    subst all
    exact .inr ⟨i,ticks,Calls.entryAgrees.2 _ _ _ (by simp) (by rw [same,result])⟩
  | success out =>
    rw [result] at all
    exact .inl ⟨_,Calls.entryAgrees.1 _ (by rw [same,result]),all⟩

/-- With every obligation valid and no permission to diverge, each run on that
    machine with enough steps returns with the postconditions. -/
theorem totalCalls (read : decode bytes = some p) (fine : Static.function p f = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.Valid p) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, Calls.entry bytes fid args b n = .success out ∧ Promises p f args out.memory.live.store out.value := by
  obtain ⟨steps,all⟩ := totalAlone fine index body made valid finite good pre
  refine ⟨steps,fun b depth enough n fuel => ?_⟩
  obtain ⟨out,done,post⟩ := all b depth enough n fuel
  exact ⟨_,Calls.entryAgrees.1 _ (by simp only [entry,read]; exact done),post⟩

/-! A program that the static check refuses. `same` returns its argument.
    `twice` calls it. The theorems hold for `same`. -/
namespace Alone

def span : Span := ⟨4294967295,0,0⟩
def int : Ty := .Int .I32
def named (n : String) : LocalDecl := ⟨.Source n 0,int,false,false,span⟩
def result : Spec := ⟨.Lift ⟨.Result,int,span⟩,.MathInt,span⟩
def first : Spec := ⟨.Lift ⟨.Local 0,int,span⟩,.MathInt,span⟩
def sameCode : Block := [⟨.Return (some (.Copy 0)),0,span⟩]
def same : Func :=
  ⟨⟨"main","same"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n"],[],[⟨⟨.Binary .Eq result first,.Bool,span⟩,.Inline,span⟩],
    none,[],[],some sameCode,none,false,span⟩
def twice : Func :=
  ⟨⟨"main","twice"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n",⟨.Temp 0,int,false,false,span⟩],[],[],
    none,[],[],some [⟨.Call (some 1) (.Fn 0) [.Value (.Copy 0)] [],0,span⟩,⟨.Return (some (.Copy 1)),1,span⟩],none,false,span⟩
def program : Program := ⟨"alone",["src/main.mkt"],[],[],[],[],[same,twice],[],none⟩

theorem refused : Static.accepts program = false := by decide
theorem checked : Static.function program same = true := by decide
theorem walked : (walk program same).isSome = true := by cbv

theorem valid : ∀ gs, walk program same = some gs → ∀ g ∈ gs, g.Valid program := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  subst inside
  intro ρ fit hyps
  simp [Term.holdsEq,Term.valVar] at hyps ⊢

theorem admits (n : Int) (low : -2147483648 ≤ n) (high : n ≤ 2147483647) : Static.Admissible program same [number n .I32] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here,decl with
    | 0,here,decl => cases here; cases decl; simp [fits,number,named,int,Data.inRange,Data.bits,Data.signed]; omega
    | i+1,here,_ => simp at here
  · simp [Value.live,Value.every,filled,number]
  · simp [Value.owners,Kind.owns,number]

/-- `same` returns on the machine with calls, for every argument. -/
theorem returns (read : decode bytes = some program) (n : Int) (low : -2147483648 ≤ n) (high : n ≤ 2147483647) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 0 sameCode,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 0 [number n .I32] b fuel = .success out ∧ Promises program same [number n .I32] out.memory.live.store out.value := by
  obtain ⟨gs,made⟩ := Option.isSome_iff_exists.mp walked
  exact totalCalls read checked rfl rfl (by rw [goals,made]; rfl)
    (fun g inside => valid gs made g ((List.mergeSort_perm _ _).mem_iff.mp inside)) rfl (admits n low high)
    ⟨.flat (by rfl),by intro c inside; simp [same] at inside⟩

end Alone

#print axioms safeAlone
#print axioms totalAlone
#print axioms fromBytesCalls
#print axioms totalCalls
#print axioms Alone.refused
#print axioms Alone.returns
end Makoto.S1.Raw.Full.Goal
