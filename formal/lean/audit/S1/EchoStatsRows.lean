import EchoStatsCalls
import StatsConstructorVerdict

/-! Use the original counter generator only where the host generator
    declines. Keep its refinement labels, sites and ordered list. The
    spawned closure has a successful empty projected derivation. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoStats
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Rows := List PairQuestions.Row
abbrev Labels := List (Option Nat × Bool × Goal.Class)

def labels (rs : Rows) : Labels := rs.map fun r => (r.goal.site,r.refined,r.goal.cls)
def forwardLabels : Labels := [(some 0,true,.assertion),(some 1,true,.assertion)]
def emptyLabels : Labels :=
  [(some 1,true,.assertion),(some 2,true,.postcondition),(some 2,false,.postcondition)]
def recordLabels : Labels :=
  [(some 1,false,.overflow),(some 5,false,.overflow),(some 9,false,.overflow),(some 13,false,.overflow),
   (some 21,true,.assertion),(some 22,true,.assertion),(some 23,true,.assertion),
   (some 23,false,.postcondition),(some 23,false,.postcondition),(some 23,false,.postcondition)]
def testLabels : Labels :=
  [(some 2,true,.assertion),(some 3,false,.assertion),(some 4,true,.assertion),(some 5,false,.assertion),
   (some 6,true,.assertion),(some 7,false,.assertion),(some 8,true,.assertion),(some 9,false,.assertion)]

def matchesRule (g : Obligation) (r : Rule) : Bool :=
  g.binders.any (fun v => decide (v.id = 0 ∧ v.ty = .Struct 1)) && applies g r

def replay : Rows → List Rule → Bool
  | [],[] => true
  | g::gs,r::rs => matchesRule g.goal r && replay gs rs
  | _,_ => false

variable {p : Schema.Program} {f : Func} {gs : Rows} {rs : List Rule} {i : Nat} {tags : Labels}

theorem replayValid [Meaning] (known : StatsRefinement.recognize p 2 = some layout)
    (proofs : ∀ r ∈ rs, Valid r) (ok : replay gs rs = true) : ∀ q ∈ gs, q.goal.Valid p := by
  induction gs generalizing rs with
  | nil => simp
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
      simp only [matchesRule,applies,Bool.and_eq_true,List.any_eq_true,
        decide_eq_true_eq,List.all_eq_true] at yes
      obtain ⟨⟨v,mem,id,ty⟩,claim,premises⟩ := yes
      intro q atRow
      rcases List.mem_cons.mp atRow with rfl | later
      · intro ρ typed facts
        have pairFit := typed v mem
        rw [Var.name,id,ty] at pairFit
        rw [← claim]
        exact proofs r (.head _) p ρ known pairFit fun h hmem => facts _ (premises h hmem)
      · exact ih (fun rule inside => proofs rule (.tail _ inside)) tail _ later

private theorem constructorValid [Meaning] (ok : StatsConstructor.verdict p f = some true)
    (made : PairQuestions.goals p f = some gs) : ∀ q ∈ gs, q.goal.Valid p := by
  obtain ⟨c,plan,_⟩ := Option.map_eq_some_iff.mp ok
  have produced : StatsConstructor.goals p f = some c.questions := by
    simp [StatsConstructor.goals,plan]
  have valid := (StatsConstructor.verdict_iff produced).mp ok
  simp only [PairQuestions.goals,PairQuestions.constructor,produced,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at made
  obtain ⟨_,same,_,_,rfl⟩ := made
  cases same
  intro q mem
  obtain ⟨row,src,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp mem)
  exact valid _ src

def accepts (p : Schema.Program) (i : Nat) (tags : Labels)
    (check : Func → Rows → Bool) : Bool :=
  p.fns[i]?.any fun f => (HostQuestions.goals p f).isNone &&
    (PairQuestions.goals p f).any fun gs => decide (labels gs = tags) && check f gs

def Checked (p : Schema.Program) (i : Nat) (tags : Labels) : Prop :=
  ∃ f gs, p.fns[i]? = some f ∧ HostQuestions.goals p f = none ∧
    PairQuestions.goals p f = some gs ∧ labels gs = tags ∧ ∀ [m : Meaning], ∀ q ∈ gs, @Obligation.Valid m p q.goal

private theorem accepted {check : Func → Rows → Bool}
    (sound : ∀ [m : Meaning] (f : Func) (gs : Rows), check f gs = true →
      PairQuestions.goals p f = some gs → ∀ q ∈ gs, @Obligation.Valid m p q.goal)
    (ok : accepts p i tags check = true) : Checked p i tags := by
  simp only [accepts,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    decide_eq_true_eq] at ok
  obtain ⟨f,idx,none,gs,made,same,proof⟩ := ok
  exact ⟨f,gs,idx,none,made,same,fun {_} => sound f gs proof made⟩

structure Bundle (p : Schema.Program) : Prop where
  forward : Checked p 13 forwardLabels
  worker : ∃ f, p.fns[14]? = some f ∧ HostQuestions.projected p f = some [] ∧
    HostQuestions.goals p f = some []
  constructorRows : Checked p 15 emptyLabels
  update : Checked p 16 recordLabels
  test : Checked p 18 testLabels

def verify (p : Schema.Program) : Bool :=
  decide (StatsRefinement.recognize p 2 = some layout) &&
  accepts p 13 forwardLabels (fun _ gs => replay gs closure) &&
  (p.fns[14]?.any fun f => (HostQuestions.projected p f).any List.isEmpty &&
    (HostQuestions.goals p f).any List.isEmpty) &&
  accepts p 15 emptyLabels (fun f _ => decide (StatsConstructor.verdict p f = some true)) &&
  accepts p 16 recordLabels (fun _ gs => replay gs record) &&
  accepts p 18 testLabels (fun _ gs => replay gs consumer)

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨known,a⟩,w,fn,⟨_,projected,rfl⟩,_,host,rfl⟩,b⟩,c⟩,d⟩ := ok
  exact ⟨accepted (fun {_} _ _ replayed _ => replayValid known closureValid replayed) a,
    ⟨w,fn,projected,host⟩,
    accepted (fun {_} _ _ yes => constructorValid (of_decide_eq_true yes)) b,
    accepted (fun {_} _ _ replayed _ => replayValid known recordValid replayed) c,
    accepted (fun {_} _ _ replayed _ => replayValid known consumerValid replayed) d⟩

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.EchoStats
