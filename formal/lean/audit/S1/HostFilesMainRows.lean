import HostFilesRows

/-! Verify the Files entry and the two callees on the same program.
    The first read is bounded by the actual four-byte initialization.
    The environment and sleep checks depend only on the status ranges. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesMainRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000

def argument (x : FilesRows.Reply) (initial current fill : Term) (width : Nat) : Rule :=
  ⟨[initial.eq (.fill width fill),current.len.eq initial.len,
     .bin .or (FilesRows.error x.status) (((Term.int 0).le x.status).and (x.status.le current.len)),
     x.result.eq x.status,x.saved.eq x.result],x.saved.le (.int width)⟩

def environment (x : FilesRows.Reply) : Rule :=
  ⟨[.bin .or (FilesRows.error x.status) ((Term.int 0).le x.status),
    x.result.eq x.status,x.saved.eq x.result],.bin .ge x.saved (.int (-4095))⟩

theorem argumentValid (x : FilesRows.Reply) (initial current fill : Term) (width : Nat) :
    Valid (argument x initial current fill width) := by
  intro p m ρ all
  simp only [argument,FilesRows.error,List.forall_mem_cons,Term.eq,Term.le,Term.and,
    Term.holdsOr,Term.holdsAnd,Term.holdsLe,Term.holdsEq,Term.valInt,Image.numInt] at all ⊢
  obtain ⟨init,same,range,first,last,_⟩ := all
  rw [last,first]
  rw [same,Term.valLen,init,Term.valFill,Image.childrenNode,List.length_replicate,Image.numInt] at range
  omega

theorem environmentValid (x : FilesRows.Reply) : Valid (environment x) := by
  intro p m ρ all
  simp only [environment,FilesRows.error,List.forall_mem_cons,Term.eq,Term.le,Term.and,
    Term.holdsOr,Term.holdsAnd,Term.holdsLe,Term.holdsGe,Term.holdsEq,Term.valInt,Image.numInt] at all ⊢
  obtain ⟨range,first,last,_⟩ := all
  rw [last,first]
  omega

def reply (a b c : Nat) : FilesRows.Reply := ⟨signed a,signed b,signed c⟩

def rules : List Rule :=
  [argument (reply 1 5 6) (.var (.free 0 (.Array (.Int .U8) 4))) (bytes 2) (.int 0) 4,
   environment (reply 8 12 13),
   FilesRows.close (reply 20 21 22)]

def accepts (g : Obligation) := rules.any (applies g)

theorem valid {p : Schema.Program} [Meaning] {g : Obligation}
    (ok : accepts g = true) : g.Valid p := by
  obtain ⟨r,mem,yes⟩ := (List.any_eq_true ..).mp ok
  apply FilesRows.satisfies _ yes
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact argumentValid _ _ _ _ _
  · exact environmentValid _
  · exact FilesRows.closeValid _

/-- The environment key is the exact U8 literal MAKOTO_TEST. -/
def key : List Nat := [77,65,75,79,84,79,95,84,69,83,84]

def literals (code : Block) : Bool :=
  match code[0]?,code[1]?,code[7]?,code[19]? with
  | some (Schema.Stmt.mk (.Let 0 (.Repeat (.Const (.Int "0" .U8)) 4)) 0 _),
    some (Schema.Stmt.mk (.Call (some 1) (.Fn 8) [.Value (.Const (.Int "1" .Usize)),.Mut ⟨0,[]⟩] []) 1 _),
    some (Schema.Stmt.mk (.Call (some 4) (.Fn 10) [.Const 0,.Mut ⟨0,[]⟩] []) 8 _),
    some (Schema.Stmt.mk (.Call (some 10) (.Fn 12) [.Value (.Const (.Int "5" .U32))] []) 21 _) => true
  | _,_,_,_ => false

structure Caller (p : Schema.Program) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [7,6,5] = true
  fn : p.fns[7]? = some f
  body : f.body = some code
  scan : Ceiling.scan p 96 2 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 3
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = []
  requires : f.requires = []
  ret : f.ret = .Int .U8
  origin : p.entry = some 7
  constant : Constant.bytes p 0 = some key
  literal : literals code = true

structure Bundle (p : Schema.Program) : Prop where
  caller : ∃ f code rows, Caller p f code rows
  files : FilesRows.Bundle p

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def caller (p : Schema.Program) : Bool :=
  (selection p [7,6,5] && decide (p.entry = some 7) && decide (Constant.bytes p 0 = some key)) &&
  p.fns[7]?.any fun f =>
    (f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Int .U8)) &&
    f.body.any (fun code => literals code && Ceiling.scan p 96 2 code) &&
    (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any fun rows => rows.length == 3 && rows.all accepts

theorem called (ok : caller p = true) : ∃ f code rows, Caller p f code rows := by
  simp only [caller,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,
    Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sel,origin⟩,keyEq⟩,f,fn,⟨⟨⟨⟨⟨params,pre⟩,ret⟩,code,body,literal,scan⟩,absent⟩,rows,walk,size,accepted⟩⟩ := ok
  exact ⟨f,code,rows,sel,fn,body,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],size,
    fun {_} g mem => valid (List.all_eq_true.mp accepted g mem),params,pre,ret,origin,keyEq,literal⟩

def verify (p : Schema.Program) := caller p && FilesRows.verify p

theorem verified (ok : verify p = true) : Bundle p := by
  obtain ⟨main,helpers⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨called main,FilesRows.verified helpers⟩

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Caller.entry [Meaning] (ok : Caller p f code rows) :
    Static.Admissible p f [] ∧ Goal.Requires p f [] := by
  refine ⟨⟨by simp [ok.params],?_,by simp,by simp⟩,?_⟩
  · simp
  · simp [Requires,Within,ok.requires]

theorem Caller.initial [Meaning] (ok : Caller p f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (initial : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) :=
  Wrapper.initialPending ok.walk ok.body ok.valid good pre initial

#print axioms checked
#print axioms Caller.entry
#print axioms Caller.initial
end Makoto.S1.HostLive.StaticFlow.FilesMainRows
