import HostWindowRows

/-! The full context of each read in draw. The first uses the random
    operation's writeback. At the loop exit the original array and the
    writeback are separate cases selected by the exit tag. -/
namespace Makoto.S1.HostLive.StaticFlow.GateRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def array : Schema.Ty := .Array (.Int .U8) 1
def arr (j : Nat) : Term := .var (.free j array)
def flag (j : Nat) : Term := .var (.free j .Bool)
def branch : Term := .var (.free 16 .MathInt)
def ticket : Term := .var (.free 9 (.Int .Usize))
def sample : Term := .var (.free 10 (.Int .U8))

def binders : List Var :=
  [⟨0,array,.version 0 0⟩,⟨1,array,.version 0 1⟩,⟨2,.Int .I64,.reply 2⟩,
   ⟨3,HostQuestions.byteSlice,.final 2 0⟩,⟨4,HostQuestions.byteSlice,.window 2⟩,
   ⟨5,array,.version 0 2⟩,⟨6,.Int .I64,.version 1 0⟩,⟨7,.Int .I64,.version 2 0⟩,
   ⟨8,.Bool,.version 3 0⟩]

def extended : List Var :=
  binders ++ [⟨9,.Int .Usize,.version 5 0⟩,⟨10,.Int .U8,.version 6 0⟩,⟨11,.Bool,.reply 8⟩,
    ⟨12,.Bool,.version 7 0⟩,⟨13,.Bool,.version 4 0⟩,⟨14,.Bool,.version 4 1⟩,
    ⟨15,.Bool,.version 4 2⟩,⟨16,.MathInt,.exit 1⟩,⟨17,array,.version 0 3⟩]

def one (a : Term) : Term :=
  let j := Term.var (.bound 0)
  (a.len.eq (.int 1)).and (.all 0 .MathInt (((Term.int 0).le j).imp
    ((j.lt (.int 1)).imp ((Term.get (.Int .U8) a j).range .U8))))

def initial : List Term := [(arr 0).eq (.fill 1 (.int 0)),one (arr 0),one (arr 1)]

def write : List Term :=
  [(signed 2).range .I64,((Term.int 0).le (bytes 3).len).and
    (((bytes 3).len.le (.int (Goal.high .Usize))).and (HostQuestions.byteFacts (bytes 3))),
   (bytes 3).len.eq (arr 1).len,HostQuestions.Fixed.status (signed 2) 0] ++
  HostQuestions.windowTerms (arr 1) (bytes 3) (signed 2) (.int 0) (.int 1) (bytes 4) ++
  [(arr 5).eq (bytes 3),(signed 6).eq (signed 2),(signed 7).eq (signed 6),(signed 7).range .I64,
   (flag 8).eq (.test false ((signed 7).eq (.int 0)))]

def accept : List Term :=
  let on := (flag 8).eq .yes
  let off := (flag 8).eq .no
  [.bin .or on off] ++
  ([ticket.eq (.int 0),ticket.range .Usize,ticket.lt (arr 5).len,
    sample.eq (.get (.Int .U8) (arr 5) ticket),sample.range .U8,
    .bin .iff ((flag 11).eq .yes) (sample.ne (.int 0)),
    (flag 12).eq (flag 11),(flag 13).eq (flag 12)].map on.imp) ++
  [off.imp ((flag 14).eq .no),on.imp ((flag 15).eq (flag 13)),
   off.imp ((flag 15).eq (flag 14)),(flag 15).eq .yes]

def first : Obligation :=
  ⟨some 6,.bounds,binders,initial ++ [Term.yes.eq .yes] ++ write ++ [(flag 8).eq .yes],
    (Term.int 0).lt (arr 5).len⟩

def last : Obligation :=
  let a := branch.eq (.int 0)
  let b := branch.eq (.int 1)
  ⟨some 13,.bounds,extended,
    initial ++ [.bin .or a b,a.imp (Term.yes.eq .no),b.imp (Term.yes.eq .yes)] ++
    (write ++ accept).map b.imp ++ [a.imp ((arr 17).eq (arr 1)),b.imp ((arr 17).eq (arr 5))],
    (Term.int 0).lt (arr 17).len⟩

def same (x y : Obligation) : Bool :=
  decide (x.site = y.site ∧ x.cls = y.cls ∧ x.binders = y.binders ∧ x.hyps = y.hyps ∧ x.claim = y.claim)

def replay : List Obligation → Bool
  | [x,y] => same x first && same y last
  | _ => false

variable {p : Schema.Program} [Meaning]

private theorem bound {ρ : Valuation} {t : Term}
    (length : (one t).holds p ρ) : ((Term.int 0).lt t.len).holds p ρ := by
  have eq : t.len.val p ρ = (Term.int 1).val p ρ := (Term.holdsAnd.mp length).1
  rw [Term.lt,Term.holdsLt,eq,Term.valInt,Term.valInt,Image.numInt,Image.numInt]
  decide

private theorem after {ρ : Valuation} (length : (one (arr 1)).holds p ρ)
    (frame : ((bytes 3).len.eq (arr 1).len).holds p ρ)
    (copy : ((arr 5).eq (bytes 3)).holds p ρ) :
    ((Term.int 0).lt (arr 5).len).holds p ρ := by
  rw [Term.eq,Term.holdsEq] at frame copy
  rw [Term.lt,Term.holdsLt,Term.valLen,copy,← Term.valLen,frame]
  exact bound length

theorem firstValid : first.Valid p := by
  intro ρ _ facts
  exact after (facts _ (List.getElem_mem (l := first.hyps) (n := 2) (by decide)))
    (facts _ (List.getElem_mem (l := first.hyps) (n := 6) (by decide)))
    (facts _ (List.getElem_mem (l := first.hyps) (n := 12) (by decide)))

theorem lastValid : last.Valid p := by
  intro ρ _ facts
  have old : (one (arr 1)).holds p ρ := facts _ (List.getElem_mem (l := last.hyps) (n := 2) (by decide))
  let a := branch.eq (.int 0)
  let b := branch.eq (.int 1)
  have choices : (Term.bin .or a b).holds p ρ := facts _ (List.getElem_mem (l := last.hyps) (n := 3) (by decide))
  change ((Term.int 0).lt (arr 17).len).holds p ρ
  rcases Term.holdsOr.mp choices with no | yes
  · have selected : (a.imp ((arr 17).eq (arr 1))).holds p ρ :=
      facts _ (List.getElem_mem (l := last.hyps) (n := 32) (by decide))
    rw [Term.lt,Term.holdsLt,Term.valLen,Term.holdsEq.mp (Term.holdsImp.mp selected no)]
    exact bound old
  · have frame : (b.imp ((bytes 3).len.eq (arr 1).len)).holds p ρ :=
      facts _ (List.getElem_mem (l := last.hyps) (n := 8) (by decide))
    have copy : (b.imp ((arr 5).eq (bytes 3))).holds p ρ :=
      facts _ (List.getElem_mem (l := last.hyps) (n := 14) (by decide))
    have selected : (b.imp ((arr 17).eq (arr 5))).holds p ρ :=
      facts _ (List.getElem_mem (l := last.hyps) (n := 33) (by decide))
    rw [Term.lt,Term.holdsLt,Term.valLen,Term.holdsEq.mp (Term.holdsImp.mp selected yes)]
    exact after old (Term.holdsImp.mp frame yes) (Term.holdsImp.mp copy yes)

omit [Meaning] in
theorem replayed {gs : List Obligation} (ok : replay gs = true) : gs = [first,last] := by
  have eq {x y : Obligation} (a : same x y = true) : x = y := by
    cases x; cases y
    simp only [same,decide_eq_true_eq,Obligation.mk.injEq] at a ⊢
    exact a
  unfold replay at ok
  split at ok <;> try contradiction
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
  rw [eq x,eq y]

def verify (p : Schema.Program) : Bool :=
  (p.fns[5]?.any fun f => (HostQuestions.goals p f).any replay) &&
    (p.fns[6]?.any fun f => (HostQuestions.goals p f).any List.isEmpty)

structure Rows (p : Schema.Program) : Prop where
  draw : ∃ f, p.fns[5]? = some f ∧ HostQuestions.goals p f = some [first,last]
  entry : ∃ f, p.fns[6]? = some f ∧ HostQuestions.goals p f = some []
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p [first,last]

omit [Meaning] in
theorem verified (ok : verify p = true) : Rows p := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨f,fn,gs,generated,accepted⟩,g,gn,_,empty,rfl⟩ := ok
  rw [replayed accepted] at generated
  refine ⟨⟨f,fn,generated⟩,⟨g,gn,empty⟩,?_⟩
  intro m row mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact firstValid
  · exact lastValid

#print axioms verified
end Makoto.S1.HostLive.StaticFlow.GateRows
