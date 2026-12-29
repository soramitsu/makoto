import HostFilesRun

/-! Check the byte predicate as its own machine entry. Ordinary proof rows
    suffice for plain straight-line statements and returns. Read back the
    Boolean result from the decoded postcondition at every successful exit. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesRows.Expected
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}
  {args : List Full.Value} {s : Store}

def simple (x : Stmt) : Bool :=
  match x.kind with
  | .Return _ => true
  | k => Sequence.plain k

private theorem usual {x : Stmt} (ok : simple x = true) (p : Schema.Program) (f : Func)
    (entry : List (Option Term)) (n : Nat) (vers : List Nat) (σ : Sym) :
    HostQuestions.stmt p f entry none x n vers σ = Goal.stmt p f entry x n vers σ := by
  obtain ⟨k,site,sp⟩ := x
  rw [HostQuestions.stmt,Goal.stmt]
  cases k <;> first | contradiction | simp only [HostQuestions.action]

private theorem sameBlock (ok : code.all simple = true) (p : Schema.Program) (f : Func)
    (entry : List (Option Term)) (n : Nat) (vers : List Nat) (σ : Sym) :
    HostQuestions.block p f entry none code n vers σ = Goal.block p f entry code n vers σ := by
  induction code generalizing n vers σ with
  | nil => rw [HostQuestions.block,Goal.block]
  | cons x xs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [HostQuestions.block,Goal.block,usual one]
    simp only [ih more]
    rfl

theorem initial [Meaning] (leaf : Leaf p f code rows) (ok : code.all simple = true)
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args)
    (prep : Calls.prepare p f args = some s) : Wrapper.Pending p f args code s (fun _ => False) := by
  have eq : HostQuestions.walk p f none = Goal.walk p f := by
    simp only [HostQuestions.walk,Goal.walk,leaf.body,Option.bind_eq_bind,Option.bind_some,sameBlock ok]
  have made := leaf.generated
  rw [Goal.goals,← eq] at made
  cases walk : HostQuestions.walk p f none with
  | none => rw [walk] at made; contradiction
  | some gs =>
    rw [walk,Option.map_some,Option.some.injEq] at made
    refine Wrapper.initialPending walk leaf.body (fun g mem => leaf.valid g ?_) good pre prep
    rw [← made]
    exact (List.mergeSort_perm _ _).mem_iff.mpr mem

def claim (c : Clause) : Bool :=
  match c.prop with
  | ⟨.Binary .Eq ⟨.Result,.Bool,_⟩
      ⟨.Binary .Eq ⟨.Local 0,.Int .U8,_⟩ ⟨.Int "37",.Int .U8,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

def check (p : Schema.Program) : Bool :=
  selection p [5] && p.fns[5]?.any fun f =>
    (f.locals[0]?.any fun d => decide (d.ty = .Int .U8)) &&
    f.requires.isEmpty && decide (f.ret = .Bool) && f.ensures.any claim &&
    f.body.any fun code => code.all simple && Sequence.chain p Sequence.closed code &&
      Ceiling.scan p 96 0 code && Sequence.ticks max code == 2

def expectedResult (args : List Full.Value) (v : Full.Value) : Prop :=
  ∃ z, args = [number z .U8] ∧ Data.inRange .U8 z = true ∧ v = bit (decide (z = 37))

private theorem entry [Meaning] (leaf : Leaf p f code rows) (d : LocalDecl)
    (local' : f.locals[0]? = some d) (ty : d.ty = .Int .U8) (empty : f.requires = [])
    (good : Static.Admissible p f args) :
    Goal.Requires p f args ∧ ∃ z, args = [number z .U8] ∧ Data.inRange .U8 z = true := by
  have count := good.count
  rw [leaf.params] at count
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp count
  have typed := Static.fitsHas (good.typed 0 v d rfl local')
  rw [ty] at typed
  obtain ⟨z,rfl,small⟩ := Static.isNumber typed
  refine ⟨⟨?_,by simp [empty]⟩,z,rfl,small⟩
  rintro (_|k) v e t found at' isSlice
  · rw [local'] at at'
    cases at'
    rw [ty] at isSlice
    contradiction
  · simp at found

private theorem comparison [Meaning] {c : Clause} {z : Int} {b : Bool}
    (mode : f.params = [⟨0,.Value⟩]) (mem : c ∈ f.ensures) (ok : claim c = true)
    (post : Goal.Promises p f [number z .U8] s (bit b)) : b = decide (z = 37) := by
  have h := post c mem
  unfold claim at ok
  split at ok <;> try contradiction
  rename_i found
  rw [found] at h
  have num : ("37".toInt?).getD 0 = 37 := by cbv
  have bool : isBool p .Bool = true := rfl
  have byte : isBool p (.Int .U8) = false := rfl
  simp only [mean,meanBinary,num,bool,byte,if_true,Bool.false_eq_true,if_false,judgedYes] at h
  have no : exclusive f 0 = false := by rw [exclusive,mode]; rfl
  rw [finals,if_neg (by simp [no])] at h
  cases b <;> simp [Goal.inputs,bit,number,image,label,Image.yes,Image.bool,Image.int] at h <;> simp [h]

theorem runs (bundle : Bundle p) (ok : check p = true)
    (idx : p.fns[5]? = some f) (good : Static.Admissible p f args) :
    ∀ input obs w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (n : Nat),
      (limit = false → 1 ≤ b.depth ∧ 2 ≤ b.steps ∧ 24 ≤ n) →
        Machine.VC.satisfies p 5 args input obs w b n limit (fun _ _ _ _ _ v => expectedResult args v) := by
  intro input obs w b depth limit n enough
  let base : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  letI := HostQuestions.Fixed.extend p obs base
  obtain ⟨g,code,rows,target⟩ := bundle.leaf
  have leaf := target
  have same := leaf.fn
  rw [idx] at same
  cases same
  simp only [check,idx,Option.any_some,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    List.isEmpty_iff,List.any_eq_true,leaf.body,beq_iff_eq] at ok
  obtain ⟨sel,⟨⟨⟨⟨d,local',ty⟩,empty⟩,ret⟩,c,mem,claimOk⟩,⟨⟨plain,chain⟩,scan⟩,time⟩ := ok
  obtain ⟨pre,z,arg,small⟩ := entry leaf d local' ty empty good
  have sat : Machine.VC.satisfies p 5 args input obs w b n limit
      (Sequence.source args (Sequence.ticks min code) (Sequence.ticks max code)) := by
    have start := fun s (prep : Calls.prepare p f args = some s) => initial leaf plain good pre prep
    apply functionIff.mp
    apply condition sel (by simp) idx leaf.body good depth
      (Sequence.checks sel idx (HostQuestions.Fixed.extendAgrees p obs base) chain start limit)
    intro total
    obtain ⟨_,steps,fuel⟩ := enough total
    rw [time]
    exact ⟨⟨96,larger (Nat.zero_le _) scan⟩,steps,fuel⟩
  obtain ⟨positive,h,x,store,slot,start,prep,runs⟩ := sat
  rw [idx] at slot
  cases slot
  refine ⟨positive,f,x,store,idx,start,prep,fun tape => ?_⟩
  specialize runs tape
  dsimp only at runs ⊢
  split at runs
  · exact runs
  · rename_i out ran
    have value := IntegerEntry.returned idx ran
    rw [ret] at value
    obtain ⟨bitVal,eq⟩ := Static.isBit value
    have post := runs.2.2.2
    rw [arg,eq] at post
    exact ⟨runs.1,z,arg,small,eq.trans (congrArg bit (comparison leaf.params mem claimOk post))⟩

#print axioms runs
end Makoto.S1.HostLive.StaticFlow.FilesRows.Expected
