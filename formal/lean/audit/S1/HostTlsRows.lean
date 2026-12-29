import HostWindowRows
import HostPairEdge
import HostValueTree
import DataSubsetScalar

/-! The ordinary helper classifies the environment reply as missing,
    unusable, or a positive size within the reported capacity. Reuse
    its checked scalar rows and prove the caller from its result clauses. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Layout where
  buffer : Term
  status : Term
  capacity : Term
  size : Term
  result : Term

def tls : Layout :=
  ⟨WindowRows.bytes 5,WindowRows.signed 7,.var (.free 8 (.Int .Usize)),
   WindowRows.signed 9,WindowRows.signed 10⟩

def rule (x : Layout) : WindowRows.Rule :=
  let missing := x.status.eq (.int (-2))
  let bad := Term.bin .or (x.status.le (.int 0)) (.bin .gt x.status x.capacity)
  let success := ((Term.int 0).lt x.status).and (x.status.le x.capacity)
  ⟨[x.capacity.eq x.buffer.len, .bin .iff (x.size.eq (.int 0)) missing,
     ((x.status.ne (.int (-2))).and bad).imp (x.size.eq (.int (-22))),
     success.imp (x.size.eq x.status), x.result.eq x.size],
   .bin .or (x.result.eq (.int (-22))) (((Term.int 0).le x.result).and (x.result.le x.buffer.len))⟩

theorem ruleValid (x : Layout) : WindowRows.Valid (rule x) := by
  intro p m ρ all
  simp only [rule,List.forall_mem_cons,Term.eq,Term.ne,Term.and,Term.imp,Term.le,Term.lt,
    Term.holdsEq,Term.holdsNe,Term.holdsAnd,Term.holdsOr,Term.holdsImp,Term.holdsIff,
    Term.holdsLe,Term.holdsGt,Term.holdsLt,Term.valInt,Image.numInt] at all ⊢
  obtain ⟨cap,missing,bad,success,result,_⟩ := all
  rw [result]
  by_cases absent : x.status.val p ρ = .int (-2)
  · right
    simp [missing.mpr absent]
  by_cases valid : 0 < (x.status.val p ρ).num ∧
      (x.status.val p ρ).num ≤ (x.capacity.val p ρ).num
  · right
    rw [success valid,← cap]
    exact ⟨Int.le_of_lt valid.1,valid.2⟩
  exact Or.inl (bad ⟨absent,by omega⟩)

theorem valid {p : Schema.Program} [Meaning] {g : Obligation} {x : Layout}
    (ok : WindowRows.applies g (rule x) = true) : g.Valid p := by
  simp only [WindowRows.applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro ρ _ hyps
  rw [← ok.1]
  exact ruleValid x p ρ fun t mem => hyps _ (ok.2 t mem)

structure Caller (p : Schema.Program) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [6,5] = true
  fn : p.fns[6]? = some f
  body : f.body = some code
  chain : Sequence.chain p (Sequence.pairValues 5) code = true
  scan : Ceiling.scan p 96 1 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 1
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩]
  requires : f.requires = []
  ret : f.ret = .Int .I64

structure Leaf [Meaning] (p : Schema.Program) (g : Func) (code : Block) (rows : List Obligation) : Prop where
  fn : p.fns[5]? = some g
  decl : Calls.declared p g = true
  ordinary : g.intrinsic = none
  params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩]
  finite : g.mayDiverge = false
  body : g.body = some code
  checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩
  generated : Goal.goals p g = some rows
  valid : ∀ o ∈ rows, o.Valid p
  tree : Sequence.valueTree code = true
  cost : Sequence.valueCost code = 12
  count : rows.length = 13

structure Bundle (p : Schema.Program) : Prop where
  caller : ∃ f code rows, Caller p f code rows
  leaf : ∃ g code rows, ∀ [m : Meaning], @Leaf m p g code rows

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def caller (p : Schema.Program) : Bool :=
  selection p [6,5] && p.fns[6]?.any fun f =>
    ((match f.params with | [⟨0,.Ref⟩,⟨1,.RefMut⟩] => true | _ => false) &&
      f.requires.isEmpty && decide (f.ret = .Int .I64)) &&
    f.body.any (fun code => Sequence.chain p (Sequence.pairValues 5) code && Ceiling.scan p 96 1 code) &&
    (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any fun rows => rows.length == 1 && rows.all (fun g => WindowRows.applies g (rule tls))

def leaf (p : Schema.Program) : Bool :=
  p.fns[5]?.any fun g =>
    (g.intrinsic.isNone && !g.mayDiverge &&
      match g.params with | [⟨0,.Value⟩,⟨1,.Value⟩] => true | _ => false) &&
    g.body.any (fun code => Sequence.valueTree code && Sequence.valueCost code == 12 &&
      match Static.block p g code (Static.begin g) with
      | some ⟨none,[]⟩ => true
      | _ => false) &&
    (Goal.goals p g).any fun rows =>
      rows.length == 13 && rows.all Subset.Scalar.accepts

theorem called (ok : caller p = true) :
    ∃ f code rows, Caller p f code rows := by
  simp only [caller,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,
    Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨sel,f,fn,⟨⟨⟨⟨⟨mode,pre⟩,ret⟩,code,body,chain,scan⟩,absent⟩,rows,walk,size,accepted⟩⟩ := ok
  have params : f.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩] := by
    split at mode <;> first | assumption | contradiction
  exact ⟨f,code,rows,sel,fn,body,chain,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],size,
    fun {_} g mem => valid (List.all_eq_true.mp accepted g mem),params,pre,ret⟩

theorem ordinary (sel : selection p [6,5] = true) (ok : leaf p = true) :
    ∃ g code rows, ∀ [m : Meaning], @Leaf m p g code rows := by
  simp only [leaf,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨g,fn,⟨⟨⟨ordinary,finite⟩,mode⟩,body,code,⟨line,size⟩,checked⟩,gs,generated,count,accepted⟩ := ok
  have params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩] := by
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
    fun goal mem => Subset.Scalar.valid (List.all_eq_true.mp accepted goal mem),line,size,count⟩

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

theorem Caller.initial [Meaning] (ok : Caller p f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (initial : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) :=
  Wrapper.initialPending ok.walk ok.body ok.valid good pre initial

#print axioms checked
#print axioms ruleValid
#print axioms Caller.initial
end Makoto.S1.HostLive.StaticFlow.TlsRows
