import HostBorrow
import HostGuardRows
import EchoRowsChecked

/-! Check both Echo callers and the ordinary parser on one decoded program.
    The parser uses its original proofs under the program's equations.
    The caller obligations are valid under every interpretation. -/
namespace Makoto.S1.HostLive.StaticFlow.PortRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Caller (p : Schema.Program) (i count : Nat) (f : Func) (code : Block)
    (rows : List Obligation) : Prop where
  selected : selection p [i,17] = true
  fn : p.fns[i]? = some f
  body : f.body = some code
  chain : Sequence.chain p (Sequence.borrow 17) code = true
  scan : Ceiling.scan p 96 1 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = count
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows

structure Parser [Meaning] (p : Schema.Program) (g : Func) (code : Block)
    (rows : List Obligation) : Prop where
  fn : p.fns[17]? = some g
  decl : Calls.declared p g = true
  ordinary : g.intrinsic = none
  params : g.params = [⟨0,.Ref⟩]
  slice : Calls.elems p g 0 = true
  bytes : ∃ d, g.locals[0]? = some d ∧ d.ty = .Slice (.Int .U8)
  finite : g.mayDiverge = false
  body : g.body = some code
  checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩
  generated : Goal.goals p g = some rows
  valid : ∀ o ∈ rows, o.Valid p

variable {p : Schema.Program} {i count : Nat}

def caller (p : Schema.Program) (i count : Nat) : Bool :=
  Sequence.caller p i 17 && p.fns[i]?.any fun f =>
    f.body.any (Ceiling.scan p 96 1) && (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any fun rows =>
      rows.length == count && rows.all (GuardRows.accepts GuardRows.echo)

theorem called (ok : caller p i count = true) :
    ∃ f code rows, Caller p i count f code rows := by
  simp only [caller,Sequence.caller,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none,beq_iff_eq] at ok
  obtain ⟨⟨sel,code',link,chain⟩,f,fn,⟨⟨⟨code,body,scan⟩,absent⟩,rows,walk,size,accepted⟩⟩ := ok
  simp only [fn,Option.bind_some,body,Option.some.injEq] at link
  subst code'
  refine ⟨f,code,rows,{
    selected := sel
    fn := fn
    body := body
    chain := chain
    scan := scan
    absent := absent
    walk := walk
    ordered := by simp [HostQuestions.goals,absent,walk]
    size := size
    valid := fun {_} g mem => GuardRows.valid (List.all_eq_true.mp accepted g mem)
  }⟩

def parser (p : Schema.Program) : Bool :=
  EchoRows.accepts EchoRows.allRows p 17 && p.fns[17]?.any fun g =>
    g.intrinsic.isNone && Calls.elems p g 0 && !g.mayDiverge &&
    g.body.any (fun code => match Static.block p g code (Static.begin g) with
      | some ⟨none,[]⟩ => true
      | _ => false) &&
    (Goal.goals p g).any fun rows => rows.length == 40

theorem parsed (sel : selection p [i,17] = true) (ok : parser p = true) :
    EchoModel.check p = true ∧ ∃ g code rows, rows.length = 40 ∧
      ∀ [m : Meaning], EchoModel.Exact m → @Parser m p g code rows := by
  simp only [parser,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨pass,g,fn,⟨⟨⟨ordinary,slice⟩,finite⟩,code,body,stat⟩,rows,generated,size⟩ := ok
  obtain ⟨test,table⟩ := EchoRows.accepted pass
  simp only [EchoParse.check,Bool.and_eq_true,fn,Option.any_some] at test
  obtain ⟨model,enabled⟩ := test
  have recg : EchoParse.recognized g = true := by
    simp only [EchoParse.enabled,Bool.and_eq_true] at enabled
    exact enabled.1.1.1.1
  have params := (EchoParse.signature recg).1
  have decl : Calls.declared p g = true := by
    obtain ⟨h,idx,accepted⟩ := member (i := 17) sel (by simp)
    rw [fn] at idx
    cases idx
    exact (Bool.and_eq_true_iff.mp accepted).1
  have checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩ := by
    split at stat <;> first | assumption | contradiction
  refine ⟨model,g,code,rows,size,?_⟩
  intro m exactModel
  obtain ⟨d,_,locals,ty⟩ := (EchoParse.signature recg).2.2.1
  refine ⟨fn,decl,ordinary,params,slice,⟨d,by simp [locals],ty⟩,finite,body,checked,generated,?_⟩
  intro q mem
  apply EchoRows.valid _ exactModel
  apply EchoRows.complete
  rw [← table g rows fn generated]
  exact List.mem_map_of_mem mem

def verify (p : Schema.Program) : Bool := caller p 8 3 && caller p 9 4 && parser p

structure Bundle (p : Schema.Program) : Prop where
  listen : ∃ f code rows, Caller p 8 3 f code rows
  limit : ∃ f code rows, Caller p 9 4 f code rows
  parse : ∃ g code rows, rows.length = 40 ∧
    ∀ [m : Meaning], EchoModel.Exact m → @Parser m p g code rows
  model : ∃ m, Follows p m
  exactModel : ∀ m, Follows p m → EchoModel.Exact m
  slots : p.specFns.length = 2

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨both,test⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨f,code,rows,listen⟩ := called first
  obtain ⟨model,g,body,gs,size,leaf⟩ := parsed listen.selected test
  have pass : EchoModel.verify bs = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,model⟩
  obtain ⟨q,repr,slots,existsModel,exactModel,_⟩ := EchoModel.sound pass
  have eq := (repr p).mp (represents decoded)
  subst q
  exact ⟨p,decoded,repr,⟨f,code,rows,listen⟩,called second,
    ⟨g,body,gs,size,leaf⟩,existsModel,exactModel,slots⟩

#print axioms checked
end Makoto.S1.HostLive.StaticFlow.PortRows
