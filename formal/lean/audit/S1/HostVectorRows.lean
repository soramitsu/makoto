import HostSignRows

/-! For vectors, check both status assertions and all three return
    branches. For main, require successful empty ordinary and host
    walks and check the exact call followed by return of its value. -/
namespace Makoto.S1.HostLive.StaticFlow.VectorRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def status (s : SignRows.Reply) (width : Nat) : WindowRows.Rule :=
  ⟨[.bin .or (((Term.int (-4095)).le s.status).and (s.status.le (.int (-1)))) (s.status.eq (.int width)),
     s.saved.eq s.status,s.result.eq s.saved],
    .bin .or (s.result.lt (.int 0)) (s.result.eq (.int width))⟩

theorem statusValid (s : SignRows.Reply) (width : Nat) : WindowRows.Valid (status s width) := by
  intro p m ρ all
  simp only [status,List.forall_mem_cons,Term.lt,Term.and,Term.le,Term.eq,Term.holdsOr,
    Term.holdsAnd,Term.holdsEq,Term.holdsLt,Term.holdsLe,Term.valInt,Image.numInt] at all ⊢
  obtain ⟨range,eq,last,_⟩ := all
  rw [last,eq]
  exact range.imp_left fun _ => by omega

def returns (z : Term) : Term :=
  .bin .or (.bin .or (.bin .or (z.eq (.int 0)) (z.eq (.int 1))) (z.eq (.int 2))) (z.eq (.int 3))

def fromSign (x y : Term) : WindowRows.Rule :=
  ⟨[.bin .or (x.eq (.int 0)) (x.eq (.int 3)),y.eq x],returns y⟩

theorem fromSignValid (x y : Term) : WindowRows.Valid (fromSign x y) := by
  intro p m ρ all
  simp only [fromSign,returns,List.forall_mem_cons,Term.eq,Term.holdsOr,Term.holdsEq] at all ⊢
  obtain ⟨value,eq,_⟩ := all
  rw [eq]
  exact value.imp_left fun zero => .inl (.inl zero)

def rules : List WindowRows.Rule :=
  let i := WindowRows.signed
  let byte := fun n => Term.var (.free n (.Int .U8))
  [status ⟨i 1,i 5,i 6⟩ 32,⟨[],returns (.int 1)⟩,
   status ⟨i 10,i 14,i 15⟩ 32,⟨[],returns (.int 2)⟩,fromSign (byte 17) (byte 18)]

theorem justified {r : WindowRows.Rule} (mem : r ∈ rules) : WindowRows.Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact statusValid _ _
  · intro p m ρ _; simp [returns,Term.eq]
  · exact statusValid _ _
  · intro p m ρ _; simp [returns,Term.eq]
  · exact fromSignValid _ _

def direct : Block → Bool
  | [⟨.Call (some 0) (.Fn 5) [] [],0,_⟩,⟨.Return (some (.Copy 0)),1,_⟩] => true
  | _ => false

structure Caller (p : Schema.Program) (i depth : Nat) (f : Func) (code : Block)
    (rows : List Obligation) : Prop where
  selected : selection p [8,5,6,7] = true
  fn : p.fns[i]? = some f
  ordinary : f.intrinsic = none
  body : f.body = some code
  scan : Ceiling.scan p 96 depth code = true
  shape : i = 8 → direct code = true
  generated : Goal.goals p f = if i = 8 then some [] else none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = if i = 8 then 0 else 5
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = []
  requires : f.requires = []
  ret : f.ret = .Int .U8

structure Bundle (p : Schema.Program) : Prop where
  selected : selection p [8,5,6,7] = true
  origin : p.entry = some 8
  vectors : ∃ f code rows, Caller p 5 2 f code rows
  main : ∃ f code rows, Caller p 8 3 f code rows

variable {p : Schema.Program} {i depth : Nat} {f : Func} {code : Block} {rows : List Obligation}

def caller (p : Schema.Program) (i depth : Nat) : Bool :=
  p.fns[i]?.any fun f =>
    (f.intrinsic.isNone && f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Int .U8)) &&
    (f.body.any fun code => Ceiling.scan p 96 depth code && (i != 8 || direct code)) &&
    (if i = 8 then (Goal.goals p f).any List.isEmpty else (Goal.goals p f).isNone) &&
    (HostQuestions.walk p f none).any fun rows =>
      if i = 8 then rows.isEmpty else rows.length == 5 && SignRows.replay rules rows

def verify (p : Schema.Program) : Bool :=
  selection p [8,5,6,7] && decide (p.entry = some 8) && caller p 5 2 && caller p 8 3

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem called (selected : selection p [8,5,6,7] = true) (ok : caller p i depth = true) :
    ∃ f code rows, Caller p i depth f code rows := by
  simp only [caller,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,
    Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  obtain ⟨f,fn,⟨⟨⟨⟨⟨⟨ordinary,params⟩,pre⟩,ret⟩,code,body,scan,shape⟩,made⟩,rows,walk,accepted⟩⟩ := ok
  by_cases slot : i = 8
  · simp [slot] at made accepted shape
    obtain ⟨_,plain,blank⟩ := (Option.any_eq_true ..).mp made
    rw [List.isEmpty_iff.mp blank] at plain
    subst rows
    exact ⟨f,code,[],selected,fn,ordinary,body,scan,fun _ => shape,
      by simpa [slot] using plain,walk,by simp [HostQuestions.goals,plain],
      by simp [slot],fun {_} _ mem => by contradiction,params,pre,ret⟩
  · simp [slot] at made accepted
    exact ⟨f,code,rows,selected,fn,ordinary,body,scan,fun eq => False.elim (slot eq),
      by simpa [slot] using made,walk,by simp [HostQuestions.goals,made,walk],
      by simpa [slot] using accepted.1,
      fun {_} => SignRows.replayValid (fun _ mem => justified mem) accepted.2,params,pre,ret⟩

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sel,origin⟩,vectors⟩,main⟩ := ok
  exact ⟨sel,origin,called sel vectors,called sel main⟩

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Bundle.entryShape (bundle : Bundle p) :
    ∃ f a b, p.fns[8]? = some f ∧
      f.body = some [⟨.Call (some 0) (.Fn 5) [] [],0,a⟩,⟨.Return (some (.Copy 0)),1,b⟩] := by
  obtain ⟨g,body,qs,main⟩ := bundle.main
  have ok := main.shape rfl
  unfold direct at ok
  split at ok <;> try contradiction
  exact ⟨g,_,_,main.fn,main.body⟩

theorem Caller.entry [Meaning] (ok : Caller p i depth f code rows) :
    Static.Admissible p f [] ∧ Goal.Requires p f [] := by
  refine ⟨⟨by simp [ok.params],?_,by simp,by simp⟩,?_,?_⟩
  · simp
  · simp [Within]
  · simp [ok.requires]

theorem Caller.initial [Meaning] (ok : Caller p i depth f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (initial : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) :=
  Wrapper.initialPending ok.walk ok.body ok.valid good pre initial

#print axioms checked
#print axioms Bundle.entryShape
#print axioms Caller.entry
#print axioms Caller.initial
end Makoto.S1.HostLive.StaticFlow.VectorRows
