import HostUpgradeRules
import HostTlsRows

/-! The two scalar arguments and the borrowed byte slice feed the
    seventeen questions of the upgrade walk. Check the nested credential
    functions against the same decoded program. -/
namespace Makoto.S1.HostLive.StaticFlow.UpgradeRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def replay (rows : List Obligation) : Bool :=
  rows.length == rules.length && (rows.zip rules).all fun pair => WindowRows.applies pair.1 pair.2

theorem replayValid [Meaning] {p : Schema.Program} {rows : List Obligation}
    (ok : replay rows = true) : Wrapper.AllGoals p rows := by
  simp only [replay,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  intro g mem
  obtain ⟨j,idx,rfl⟩ := List.getElem_of_mem mem
  have lt : j < rules.length := ok.1 ▸ idx
  have paired : (rows[j],rules[j]) ∈ rows.zip rules := by
    have inside : j < (rows.zip rules).length := by rw [List.length_zip]; omega
    simpa only [List.getElem_zip] using List.getElem_mem inside
  have one := ok.2 _ paired
  simp only [WindowRows.applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at one
  intro ρ _ hyps
  rw [← one.1]
  exact justified (List.getElem_mem lt) p ρ fun h hmem => hyps _ (one.2 h hmem)

structure Caller (p : Schema.Program) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [7,6,5] = true
  fn : p.fns[7]? = some f
  ordinary : f.intrinsic = none
  finite : f.mayDiverge = false
  body : f.body = some code
  scan : Ceiling.scan p 96 2 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 17
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩]
  socket : ∃ d, f.locals[0]? = some d ∧ d.ty = .Int .I64
  mode : ∃ d, f.locals[1]? = some d ∧ d.ty = .Int .U8
  slice : ∃ d, f.locals[2]? = some d ∧ d.ty = .Slice (.Int .U8)
  requires : f.requires = []
  ret : f.ret = .Int .I64
  wide : Goal.wide p = true

structure Bundle (p : Schema.Program) : Prop where
  caller : ∃ f code rows, Caller p f code rows
  tls : TlsRows.Bundle p

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def signature (f : Func) : Bool :=
  (match f.params with | [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩] => true | _ => false) &&
  (f.locals[0]?.any fun d => decide (d.ty = .Int .I64)) &&
  (f.locals[1]?.any fun d => decide (d.ty = .Int .U8)) &&
  (f.locals[2]?.any fun d => decide (d.ty = .Slice (.Int .U8))) &&
  f.requires.isEmpty && decide (f.ret = .Int .I64)

def caller (p : Schema.Program) : Bool :=
  selection p [7,6,5] && Goal.wide p && p.fns[7]?.any fun f =>
    f.intrinsic.isNone && !f.mayDiverge && signature f &&
    f.body.any (Ceiling.scan p 96 2) && (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any replay

theorem called (ok : caller p = true) : ∃ f code rows, Caller p f code rows := by
  simp only [caller,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨sel,wide⟩,f,fn,⟨⟨⟨⟨⟨ordinary,finite⟩,sig⟩,code,body,scan⟩,absent⟩,rows,walk,accepted⟩⟩ := ok
  simp only [signature,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,decide_eq_true_eq] at sig
  obtain ⟨⟨⟨⟨⟨modes,socket⟩,mode⟩,slice⟩,pre⟩,ret⟩ := sig
  have params : f.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩] := by
    split at modes <;> first | assumption | contradiction
  have count : rows.length = rules.length := eq_of_beq (Bool.and_eq_true_iff.mp accepted).1
  exact ⟨f,code,rows,sel,fn,ordinary,finite,body,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],count,
    fun {_} => replayValid accepted,params,socket,mode,slice,pre,ret,wide⟩

def verify (p : Schema.Program) := caller p && TlsRows.verify p

theorem verified (ok : verify p = true) : Bundle p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨called a,TlsRows.verified b⟩

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Caller.entry [Meaning] (ok : Caller p f code rows) {args : List Full.Value}
    (good : Static.Admissible p f args) : Goal.Requires p f args := by
  refine ⟨?_,by simp [ok.requires]⟩
  intro i v d ty arg local' kind
  have fit := Static.fitsHas (good.typed i v d arg local')
  rw [kind] at fit
  cases fit with
  | gap no => contradiction
  | slice len _ =>
    simp [most,ok.wide,Full.Value.children]
    omega

theorem Caller.initial [Meaning] (ok : Caller p f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (initial : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) :=
  Wrapper.initialPending ok.walk ok.body ok.valid good pre initial

#print axioms checked
#print axioms Caller.entry
#print axioms Caller.initial
end Makoto.S1.HostLive.StaticFlow.UpgradeRows
