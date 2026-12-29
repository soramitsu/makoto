import HostFilesRules
import HostScalarEdge
import HostValueTiming

/-! Check the complete file caller and the scalar callee in one program.
    The eight host-walk rows and one ordinary row need no interpretation
    of host observations or package specification functions. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Caller (p : Schema.Program) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [6,5] = true
  fn : p.fns[6]? = some f
  body : f.body = some code
  chain : Sequence.chain p (Sequence.byValue 5) code = true
  scan : Ceiling.scan p 96 1 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 8
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = []
  requires : f.requires = []
  ret : f.ret = .Int .U8

structure Leaf [Meaning] (p : Schema.Program) (g : Func) (code : Block) (rows : List Obligation) : Prop where
  fn : p.fns[5]? = some g
  decl : Calls.declared p g = true
  ordinary : g.intrinsic = none
  params : g.params = [⟨0,.Value⟩]
  finite : g.mayDiverge = false
  body : g.body = some code
  checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩
  generated : Goal.goals p g = some rows
  valid : ∀ o ∈ rows, o.Valid p
  line : Sequence.valueLine code = true
  size : code.length = 2
  count : rows.length = 1

structure Bundle (p : Schema.Program) : Prop where
  caller : ∃ f code rows, Caller p f code rows
  leaf : ∃ g code rows, ∀ [m : Meaning], @Leaf m p g code rows

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def caller (p : Schema.Program) : Bool :=
  selection p [6,5] && p.fns[6]?.any fun f =>
    (f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Int .U8)) &&
    f.body.any (fun code => Sequence.chain p (Sequence.byValue 5) code && Ceiling.scan p 96 1 code) &&
    (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any fun rows => rows.length == 8 && rows.all (accepts files)

def leaf (p : Schema.Program) : Bool :=
  p.fns[5]?.any fun g =>
    (g.intrinsic.isNone && !g.mayDiverge &&
      match g.params with | [⟨0,.Value⟩] => true | _ => false) &&
    g.body.any (fun code => Sequence.valueLine code && code.length == 2 &&
      match Static.block p g code (Static.begin g) with
      | some ⟨none,[]⟩ => true
      | _ => false) &&
    (Goal.goals p g).any fun rows =>
      rows.length == 1 && rows.all (fun g => WindowRows.applies g expected)

theorem called (ok : caller p = true) :
    ∃ f code rows, Caller p f code rows := by
  simp only [caller,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,
    Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨sel,f,fn,⟨⟨⟨⟨⟨params,pre⟩,ret⟩,code,body,chain,scan⟩,absent⟩,rows,walk,size,accepted⟩⟩ := ok
  exact ⟨f,code,rows,sel,fn,body,chain,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],size,
    fun {_} g mem => valid (List.all_eq_true.mp accepted g mem),params,pre,ret⟩

theorem ordinary (sel : selection p [6,5] = true) (ok : leaf p = true) :
    ∃ g code rows, ∀ [m : Meaning], @Leaf m p g code rows := by
  simp only [leaf,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨g,fn,⟨⟨⟨ordinary,finite⟩,mode⟩,body,code,⟨line,size⟩,checked⟩,gs,generated,count,accepted⟩ := ok
  have params : g.params = [⟨0,.Value⟩] := by
    split at mode <;> first | assumption | contradiction
  have stat : Static.block p g body (Static.begin g) = some ⟨none,[]⟩ := by
    split at checked <;> first | assumption | contradiction
  have decl : Calls.declared p g = true := by
    obtain ⟨h,idx,yes⟩ := member (i := 5) sel (by simp)
    rw [fn] at idx
    cases idx
    exact (Bool.and_eq_true_iff.mp yes).1
  refine ⟨g,body,gs,?_⟩
  intro m
  exact ⟨fn,decl,ordinary,params,finite,code,stat,generated,
    fun goal mem => expectedValid (List.all_eq_true.mp accepted goal mem),line,size,count⟩

def verify (p : Schema.Program) := caller p && leaf p

theorem verified (ok : verify p = true) : Bundle p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨f,code,gs,call⟩ := called a
  exact ⟨⟨f,code,gs,call⟩,ordinary call.selected b⟩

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
end Makoto.S1.HostLive.StaticFlow.FilesRows
