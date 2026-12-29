import HostSignRules

/-! Replay the full walks in generator order. Check the caller,
    the body of its wrapper, and its four-parameter slice signature. -/
namespace Makoto.S1.HostLive.StaticFlow.SignRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def replay : List WindowRows.Rule → List Obligation → Bool
  | [],[] => true
  | r::rs,g::gs => WindowRows.applies g r && replay rs gs
  | _,_ => false

theorem replayValid [Meaning] {p : Schema.Program} {rs : List WindowRows.Rule} {gs : List Obligation}
    (yes : ∀ r ∈ rs, WindowRows.Valid r) (ok : replay rs gs = true) :
    Wrapper.AllGoals p gs := by
  induction rs generalizing gs with
  | nil =>
    cases gs with
    | nil => simp [Wrapper.AllGoals]
    | cons => contradiction
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      rw [replay,Bool.and_eq_true] at ok
      obtain ⟨one,rest⟩ := ok
      intro t mem
      rcases List.mem_cons.mp mem with rfl | inside
      · simp only [WindowRows.applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at one
        intro ρ _ hyps
        rw [← one.1]
        exact yes r (List.mem_cons_self ..) p ρ fun h hmem => hyps _ (one.2 h hmem)
      · exact ih (fun rule rmem => yes rule (.tail _ rmem)) rest t inside

structure Caller (p : Schema.Program) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [6,7] = true
  fn : p.fns[6]? = some f
  body : f.body = some code
  scan : Ceiling.scan p 96 1 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 13
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = []
  requires : f.requires = []
  ret : f.ret = .Int .U8

structure Leaf (p : Schema.Program) (g : Func) (h : Wrapper.Head) (qs : List Obligation) : Prop where
  fn : p.fns[7]? = some g
  ordinary : g.intrinsic = none
  params : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩]
  slices : ∀ j, j < 4 → ∃ d, g.locals[j]? = some d ∧ d.ty = .Slice (.Int .U8)
  body : g.body = some h.body
  recognized : Wrapper.recognize p h.body = some h
  away : 4 ≤ h.dst
  absent : Goal.goals p g = none
  walk : HostQuestions.walk p g none = some qs
  ordered : HostQuestions.goals p g = some (qs.mergeSort Obligation.before)
  size : qs.length = 8
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p qs

structure Bundle (p : Schema.Program) : Prop where
  caller : ∃ f code rows, Caller p f code rows
  leaf : ∃ g h qs, Leaf p g h qs

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def caller (p : Schema.Program) : Bool :=
  selection p [6,7] && p.fns[6]?.any fun f =>
    (f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Int .U8)) &&
    f.body.any (Ceiling.scan p 96 1) && (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any fun rows => rows.length == 13 && replay rules rows

def leaf (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun g =>
    (g.intrinsic.isNone &&
      match g.params with | [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] => true | _ => false) &&
    ((List.range 4).all fun j => g.locals[j]?.any fun d => decide (d.ty = .Slice (.Int .U8))) &&
    (g.body.any fun code => (Wrapper.recognize p code).any fun h => decide (4 ≤ h.dst)) &&
    (Goal.goals p g).isNone && (HostQuestions.walk p g none).any fun qs =>
      qs.length == 8 && replay (WindowRows.rules WindowRows.prefixLayout) qs

def verify (p : Schema.Program) := caller p && leaf p
def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem called (ok : caller p = true) : ∃ f code rows, Caller p f code rows := by
  simp only [caller,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,
    Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨sel,f,fn,⟨⟨⟨⟨⟨params,pre⟩,ret⟩,code,body,scan⟩,absent⟩,rows,walk,size,accepted⟩⟩ := ok
  exact ⟨f,code,rows,sel,fn,body,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],size,
    fun {_} => replayValid (fun _ mem => justified mem) accepted,params,pre,ret⟩

theorem wrapped (ok : leaf p = true) : ∃ g h qs, Leaf p g h qs := by
  simp only [leaf,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,List.mem_range,
    Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨g,fn,⟨⟨⟨⟨ordinary,mode⟩,slices⟩,code,body,h,shape,away⟩,absent⟩,qs,walk,size,accepted⟩ := ok
  obtain ⟨rfl,_,_⟩ := Wrapper.parts shape
  have params : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] := by
    split at mode <;> first | assumption | contradiction
  exact ⟨g,h,qs,fn,ordinary,params,slices,body,shape,away,absent,walk,
    by simp [HostQuestions.goals,absent,walk],size,
    fun {_} => replayValid (fun _ mem => WindowRows.justified mem) accepted⟩

theorem verified (ok : verify p = true) : Bundle p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨called a,wrapped b⟩

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Caller.entry [Meaning] (ok : Caller p f code rows) :
    Static.Admissible p f [] ∧ Goal.Requires p f [] := by
  refine ⟨⟨by simp [ok.params],?_,by simp,by simp⟩,?_,?_⟩
  · simp
  · simp [Within]
  · simp [ok.requires]

theorem Caller.initial [Meaning] (ok : Caller p f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (initial : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) :=
  Wrapper.initialPending ok.walk ok.body ok.valid good pre initial

#print axioms checked
#print axioms Caller.entry
#print axioms Caller.initial
end Makoto.S1.HostLive.StaticFlow.SignRows
