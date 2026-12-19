import MutOrder

/-! Private procedures with whole-root word loans. Entry arguments and
current slots have separate coordinates in postconditions, including
after multiple writes through the same formal. -/
namespace Makoto.S1.Mutable
open Bridge Owned Emit

inductive Step where
  | put (site dst : Nat) (a : Arg)
  | binary (site dst : Nat) (op : Bin) (a b : Arg)
  | cmp (site dst : Nat) (op : Bin) (a b : Arg)
  | check (site : Nat) (prop : Formula)
  | call (site : Nat) (dst : Option Nat) (target : Nat) (args : List Actual)
  deriving DecidableEq

inductive Cmd where
  | skip
  | atom (step : Step)
  | ret (site : Nat) (result : Option Arg)
  | brk (site depth : Nat)
  | cont (site depth : Nat)
  | seq (a b : Cmd)
  | branch (site : Nat) (test : Arg) (a b : Cmd)
  | loop (site : Nat) (head : Cmd) (test : Arg) (qs rank : List Formula) (body : Cmd)
  deriving DecidableEq

def Cmd.atoms : Cmd → List Step
  | .skip | .ret .. | .brk .. | .cont .. => []
  | .atom step => [step]
  | .seq a b | .branch _ _ a b | .loop _ a _ _ _ b => a.atoms ++ b.atoms

structure Fn where
  base : Proc
  params : List Schema.ParamMode
  mutableLocals : List Nat
  body : Cmd
  returnsWord : Bool
  deriving DecidableEq

def Fn.steps (f : Fn) := f.body.atoms

inductive Entry where
  | builtin
  | main
  | proc (f : Fn)
  deriving DecidableEq

abbrev Table := List Entry

def ranks (ds : Table) (id : Nat) : List Formula :=
  match ds[id]? with
  | some (.proc f) => f.base.rank.getD []
  | _ => []

def level (ds : Table) := graphPriority ds fun
  | .proc f => f.steps.filterMap fun
    | .call _ _ j _ => some j
    | _ => none
  | _ => []

def Fn.mutable (f : Fn) (i : Nat) : Bool :=
  if i < f.params.length then f.params[i]? == some .RefMut else f.mutableLocals.contains i

def Fn.editable (f : Fn) (i : Nat) := i ≥ f.params.length || f.mutable i

def pair {α : Type} (entry now : Nat → Option α) (i : Nat) : Option α :=
  if i % 2 = 0 then now (i / 2) else entry (i / 2)

def Safe (s : State) := ∀ i x, s i = some x → wf x

structure Frame (f : Fn) (old s : State) : Prop where
  safe : Safe s
  live : ∀ i, i < f.params.length → (s i).isSome = true
  frozen : ∀ i, i < f.params.length → f.params[i]? ≠ some .RefMut → s i = old i
  typed : Typed f.base s

def post (f : Fn) (old s : State) (v : Int) :=
  Frame f old s ∧ wf v ∧ clauses (pair old s) (if f.returnsWord then some v else none) f.base.ensures

def argsOf (args : List Actual) := args.map Actual.value

def incoming (args : List Actual) (s : State) : State :=
  ((prepare args s).map Prod.fst).getD (fun _ => none)

def outgoing (args : List Actual) (dst : Option Nat) (s out : State) (v : Int) : State :=
  ((prepare args s >>= fun pair => Owned.finish args dst pair.2 out v).map Prod.fst).getD
    (fun _ => none)

def enabled (id site : Nat) (test : State → Bool) (next : Code State Int) :=
  Code.branch test next (.abort ⟨id,site,"invalid-frame",1⟩)

def store (id site dst : Nat) (test : State → Bool) (value : State → Int) :=
  enabled id site (fun s => test s && decide (wf (value s)))
    (.act (.checked fun s => .ok (Bridge.set s dst (value s))))

def code (id : Nat) : Step → Code State Int
  | .put site dst a => store id site dst (fun s => initialized s a) (fun s => read s a)
  | .binary site dst op a b | .cmp site dst op a b =>
    store id site dst (fun s => initialized s a && initialized s b)
      (fun s => compute op (read s a) (read s b))
  | .check _ q => .check (fun s => holds s none q)
  | .call site dst j args =>
    enabled id site (fun s => (prepare args s).isSome)
      (.call j (incoming args) (outgoing args dst))

def finish (id site : Nat) : Option Arg → Code State Int
  | none => .ret (fun _ => 0)
  | some a => enabled id site (fun s => initialized s a) (.ret (fun s => read s a))

def execute (id : Nat) (f : Fn) : Cmd → Code State Int
  | .skip => .skip
  | .atom a => code id a
  | .ret site r => finish id site r
  | .brk _ d => .brk d
  | .cont _ d => .cont d
  | .seq a b => .seq (execute id f a) (execute id f b)
  | .branch site test a b => choose id site f.base test (execute id f a) (execute id f b)
  | .loop site head test qs rank body =>
    .loop (inv qs rank) (order rank)
      (.seq (execute id f head) (choose id site f.base test (execute id f body) (.brk 0)))

def block (id : Nat) (f : Fn) := execute id f f.body

def function (id : Nat) (f : Fn) : Function State Int :=
  ⟨block id f,pre f.base,post f,true⟩

def program (ds : Table) : Program State Int where
  lookup id := match ds[id]? with
    | some (.proc f) => function id f
    | some .main => ⟨.ret (fun _ => 0), (· = initial []), fun _ _ v => v = 0, true⟩
    | _ => ⟨.abort ⟨id,0,"invalid-entry",1⟩,fun _ => False,fun _ _ _ => False,true⟩
  order := callsBelow (level ds) (ranks ds)

variable {f g : Fn} {s old out : State} {dst : Option Nat} {args : List Actual} {v : Int}

theorem Frame.write {i : Nat} {b : Bool} (fr : Frame f old s) (allowed : f.editable i) (word : wf v)
    (slot : kind f.base i = some b) (valid : fits b v) :
    Frame f old (Bridge.set s i v) := by
  constructor
  · intro j x h
    by_cases eq : j = i
    · simp [Bridge.set,eq] at h
      exact h ▸ word
    · exact fr.safe _ _ (by simpa [Bridge.set,eq] using h)
  · intro j lt
    by_cases eq : j = i <;> simp [Bridge.set,eq,fr.live j lt]
  · intro j lt fixed
    have ne : j ≠ i := by
      rintro rfl
      simp [Fn.editable,Fn.mutable,lt,Nat.not_le_of_lt lt] at allowed
      exact fixed (by simp [lt,allowed])
    rw [Bridge.set,if_neg ne,fr.frozen j lt fixed]
  · intro j x h
    by_cases eq : j = i
    · simp [Bridge.set,eq] at h
      exact ⟨b,eq ▸ slot,h ▸ valid⟩
    · exact fr.typed _ _ (by simpa [Bridge.set,eq] using h)

theorem Frame.resume (fr : Frame f old s) (result : post g (actual s (argsOf args)) out v)
    (loans : legal f.mutable g.params args dst = true)
    (dest : ∀ i, dst = some i → f.params.length ≤ i)
    (slots : ∀ i, dst = some i ∨ (∃ k, (k,i) ∈ edits args) → kind f.base i = some false) :
    Frame f old (Owned.resume args dst s out v) := by
  have changes (i : Nat) : Owned.resume args dst s out v i = s i ∨
      (f.editable i = true ∧ ∃ x, Owned.resume args dst s out v i = some x ∧ wf x) := by
    by_cases d : dst = some i
    · subst dst
      exact .inr ⟨by simp [Fn.editable,dest i rfl],_,Owned.result,result.2.1⟩
    by_cases hit : ∃ k, (k,i) ∈ edits args
    · obtain ⟨k,m⟩ := hit
      obtain ⟨bound,write,_⟩ := edit_ok loans m
      obtain ⟨x,ox⟩ := Option.isSome_iff_exists.mp (result.1.live _ bound)
      exact .inr ⟨by simp [Fn.editable,write],x,(writeback_edit loans m).trans ox,
        result.1.safe _ _ ox⟩
    exact .inl (unchanged_edit d (by simpa using hit))
  constructor
  · intro i x atI
    rcases changes i with eq | ⟨_,y,eq,w⟩
    · exact fr.safe _ _ (eq.symm.trans atI)
    · cases Option.some.inj (eq.symm.trans atI)
      exact w
  · intro i hi
    rcases changes i with eq | ⟨_,y,eq,_⟩ <;> simp [eq,fr.live i hi]
  · intro i hi fixed
    rcases changes i with eq | ⟨write,_⟩
    · exact eq.trans (fr.frozen i hi fixed)
    · simp [Fn.editable,Fn.mutable,hi,Nat.not_le_of_lt hi] at write
      exact (fixed (by simp [hi,write])).elim
  · intro i x h
    rcases changes i with eq | ⟨_,y,eq,w⟩
    · exact fr.typed _ _ (eq.symm.trans h)
    · by_cases hit : dst = some i ∨ (∃ k, (k,i) ∈ edits args)
      · cases Option.some.inj (eq.symm.trans h)
        exact ⟨false,slots i hit,w⟩
      · have same := unchanged_edit (not_or.mp hit).1 (not_exists.mp (not_or.mp hit).2)
          (s := s) (out := out) (v := v)
        exact fr.typed _ _ (same.symm.trans h)

end Makoto.S1.Mutable
