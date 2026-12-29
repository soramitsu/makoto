import HostTlsMainRules

/-! Replay all thirty-seven ordered questions of the TLS entry. Its
    checked selection includes both ordinary callees and their callees.
    The three extra frames cover the nested credential path. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsMainRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def tags : List (Option Nat × Goal.Class) :=
  let b := fun i => (some i,Goal.Class.bounds)
  let o := fun i => (some i,Goal.Class.overflow)
  [b 24,b 28,b 34,b 40,b 46,b 52,b 56,o 58,o 59,b 60,o 62,o 63,o 64,b 65,o 67,o 68,o 69,
   b 70,o 72,o 73,o 74,b 75,o 77,o 78,o 79,o 87,b 93,o 95,b 96,b 96,b 126,o 142,b 143,
   b 143,o 155,b 156,b 156]

def replay (rows : List Obligation) : Bool :=
  decide (rows.map (fun g => (g.site,g.cls)) = tags) &&
    (rows.zip rules).all fun pair => WindowRows.applies pair.1 pair.2

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

theorem replayValid [Meaning] (ok : replay rows = true) : Wrapper.AllGoals p rows := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have len : rows.length = rules.length := by
    have eq := congrArg List.length ok.1
    rw [List.length_map] at eq
    exact eq
  intro g mem
  obtain ⟨j,idx,rfl⟩ := List.getElem_of_mem mem
  have lt : j < rules.length := len ▸ idx
  have paired : (rows[j],rules[j]) ∈ rows.zip rules := by
    have inside : j < (rows.zip rules).length := by rw [List.length_zip]; omega
    simpa only [List.getElem_zip] using List.getElem_mem inside
  have one := ok.2 _ paired
  simp only [WindowRows.applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at one
  intro ρ _ hyps
  rw [← one.1]
  exact justified (List.getElem_mem lt) p ρ fun h hmem => hyps _ (one.2 h hmem)

structure Caller (p : Schema.Program) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [9,8,7,6,5] = true
  fn : p.fns[9]? = some f
  ordinary : f.intrinsic = none
  finite : f.mayDiverge = false
  body : f.body = some code
  scan : Ceiling.scan p 96 3 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  sites : rows.map (fun g => (g.site,g.cls)) = tags
  size : rows.length = 37
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows
  params : f.params = []
  requires : f.requires = []
  ensures : f.ensures = []
  ret : f.ret = .Int .U8
  origin : p.entry = some 9

def verify (p : Schema.Program) : Bool :=
  selection p [9,8,7,6,5] && (p.entry == some 9) && p.fns[9]?.any fun f =>
    (f.intrinsic.isNone && !f.mayDiverge) &&
    (f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty && decide (f.ret = .Int .U8)) &&
    f.body.any (Ceiling.scan p 96 3) && (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any replay

theorem verified (ok : verify p = true) : ∃ f code rows, Caller p f code rows := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,Bool.not_eq_true',
    Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨sel,entry⟩,f,fn,⟨⟨⟨⟨⟨ordinary,finite⟩,sig⟩,code,body,scan⟩,absent⟩,rows,walk,accepted⟩⟩ := ok
  obtain ⟨⟨⟨params,pre⟩,post⟩,ret⟩ := sig
  have sites := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
  have size := congrArg List.length sites
  rw [List.length_map] at size
  exact ⟨f,code,rows,sel,fn,ordinary,finite,body,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],sites,size,fun {_} => replayValid accepted,
    params,pre,post,ret,entry⟩

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f code rows, Caller p f code rows := by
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
end Makoto.S1.HostLive.StaticFlow.TlsMainRows
