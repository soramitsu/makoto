import HostCryptoCover
import HostTlsSize

/-! Closed Gate helpers. Check the assertion and the byte comparison on
    the generated rows. The corresponding host walk is the ordinary walk
    and neither instruction sequence needs a reply from the host. -/
namespace Makoto.S1.HostLive.StaticFlow.GateHelpers
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {i : Nat} {f : Func} {code : Block} {rows : List Obligation}

def rule (i : Nat) : WindowRows.Rule :=
  if i = 7 then ⟨[],.bin .eq (.bin .add (.int 1) (.int 1)) (.int 2)⟩
  else
    let different := Term.bin .ne (.var (.free 0 (.Int .U8))) (.int 0)
    let answer := Term.var (.free 1 .Bool)
    ⟨[answer.eq (.test false different)],.bin .iff (answer.eq .yes) different⟩

theorem sound (i : Nat) : WindowRows.Valid (rule i) := by
  unfold rule
  split
  · intro p _ ρ _
    rfl
  · intro p _ ρ hyps
    have eq := hyps _ (List.mem_cons_self ..)
    simp only [Term.eq,Term.holdsEq,Term.valTest] at eq
    simp only [Term.eq,Term.holdsIff,Term.holdsEq,eq]
    exact judgedYes

def question (i : Nat) (rows : List Obligation) : Bool :=
  match rows with
  | [g] =>
    decide ((g.site,g.cls) = if i = 7 then (some 0,.assertion) else (some 1,.postcondition)) &&
    WindowRows.applies g (rule i)
  | _ => false

theorem valid [Meaning] (ok : question i rows = true) : Wrapper.AllGoals p rows := by
  unfold question at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,WindowRows.applies,List.all_eq_true,decide_eq_true_eq] at ok
  intro g mem ρ _ hyps
  obtain rfl := List.mem_singleton.mp mem
  rw [← ok.2.1]
  exact sound i p ρ (fun h member => hyps h (ok.2.2 h member))

def clause (c : Clause) : Bool :=
  match c.prop with
  | ⟨.Binary .Eq ⟨.Result,.Bool,_⟩
      ⟨.Binary .Ne ⟨.Local 0,.Int .U8,_⟩ ⟨.Int "0",.Int .U8,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

def signature (i : Nat) (f : Func) : Bool :=
  !f.mayDiverge && f.requires.isEmpty &&
  if i = 7 then
    f.name.modName == "main" && f.name.name == "nothing_to_test_without_the_host" &&
    f.params.isEmpty && f.ensures.isEmpty && decide (f.ret = .Unit)
  else
    i == 8 && f.name.modName == "selection" && f.name.name == "accepts" &&
    (match f.params with | [⟨0,.Value⟩] => true | _ => false) && (f.locals[0]?.any fun d => decide (d.ty = .Int .U8)) &&
    f.ensures.length == 1 && f.ensures.any clause && decide (f.ret = .Bool)

def check (p : Schema.Program) (i : Nat) : Bool :=
  selection p [i] && p.fns[i]?.any fun f =>
    signature i f && SignRows.directContract f && f.body.any fun code =>
      TlsSize.simple code && Sequence.chain p Sequence.closed code && Ceiling.scan p 96 0 code &&
      Sequence.ticks max code == 2 && (Goal.goals p f).any (question i)

def verify (p : Schema.Program) : Bool := check p 7 && check p 8

structure Leaf (p : Schema.Program) (i : Nat) (f : Func) (code : Block) (rows : List Obligation) : Prop where
  selected : selection p [i] = true
  fn : p.fns[i]? = some f
  body : f.body = some code
  header : signature i f = true
  direct : SignRows.directContract f = true
  simple : TlsSize.simple code = true
  chain : Sequence.chain p Sequence.closed code = true
  scan : Ceiling.scan p 96 0 code = true
  time : Sequence.ticks max code = 2
  generated : Goal.goals p f = some rows
  host : HostQuestions.goals p f = some rows
  count : rows.length = 1
  all : ∀ [m : Meaning], @Wrapper.AllGoals m p rows

theorem verified (ok : check p i = true) : ∃ f code rows, Leaf p i f code rows := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at ok
  obtain ⟨sel,f,idx,⟨header,direct⟩,code,body,⟨⟨⟨simple,chain⟩,scan⟩,time⟩,rows,gen,yes⟩ := ok
  refine ⟨f,code,rows,sel,idx,body,header,direct,simple,chain,scan,time,gen,
    HostQuestions.retains p f gen,?_,fun {_} => valid yes⟩
  unfold question at yes
  split at yes <;> first | rfl | contradiction

theorem Leaf.initial [Meaning] (leaf : Leaf p i f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (prep : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) := by
  have made := leaf.generated
  rw [Goal.goals,← TlsSize.sameWalk leaf.body leaf.simple] at made
  cases walk : HostQuestions.walk p f none with
  | none => rw [walk] at made; contradiction
  | some gs =>
    rw [walk,Option.map_some,Option.some.injEq] at made
    refine Wrapper.initialPending walk leaf.body (fun g mem => leaf.all g ?_) good pre prep
    rw [← made]
    exact (List.mergeSort_perm _ _).mem_iff.mpr mem

theorem result [base : Meaning] (ok : check p i = true) : CryptoCover.Result p i := by
  intro f code idx body args good pre
  obtain ⟨g,x,rows,leaf⟩ := verified ok
  have found := leaf.fn
  rw [idx] at found
  cases found
  have got := leaf.body
  rw [body] at got
  cases got
  refine ⟨1,2,24,by decide,?_⟩
  intro input obs w b positive limit n enough
  letI := HostQuestions.Fixed.extend p obs base
  have sat : satisfies p i args input obs w b n limit
      (Sequence.source args (Sequence.ticks min code) (Sequence.ticks max code)) := by
    have start := fun s (prep : Calls.prepare p f args = some s) =>
      leaf.initial good (SignRows.requires leaf.direct pre) prep
    apply functionIff.mp
    apply condition leaf.selected (by simp) idx body good positive
      (Sequence.checks leaf.selected idx (HostQuestions.Fixed.extendAgrees p obs base) leaf.chain start limit)
    intro total
    obtain ⟨_,steps,fuel⟩ := enough total
    rw [leaf.time]
    exact ⟨⟨96,larger (Nat.zero_le _) leaf.scan⟩,steps,fuel⟩
  apply Wrapper.consequence idx sat
  exact fun _ _ _ _ post => SignRows.post leaf.direct post.2.2

theorem runs [Meaning] (ok : verify p = true) : CryptoCover.Result p 7 ∧ CryptoCover.Result p 8 :=
  ⟨result (Bool.and_eq_true_iff.mp ok).1,result (Bool.and_eq_true_iff.mp ok).2⟩

def verifyBytes (bs : List UInt8) : Bool := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ verify p = true ∧
      ∀ [m : Meaning], @CryptoCover.Result m p 7 ∧ @CryptoCover.Result m p 8 := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have dec : WindowRows.decode bs = Raw.decodeAll bs := by
    simp only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at read
  exact ⟨p,read,uniqueAt read,yes,fun {_} => runs yes⟩

#print axioms verified
#print axioms runs
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.GateHelpers
