import HostWindowRows

/-! The projected questions at the entry and worker of the Echo service.
    The counter increment uses three of the hypotheses on its path. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoMainRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def accepted : Term := .var (.free 34 (.Int .U64))
def below : Term := .var (.free 44 .Bool)

def increment : Rule :=
  ⟨[accepted.range .U64,below.eq (.test false (accepted.lt (.int (high .U64)))),
    below.eq .yes],(Term.bin .add accepted (.int 1)).range .U64⟩

theorem safe [Meaning] (x : Int) (bounded : Data.inRange .U64 x = true) (less : x < high .U64) :
    Data.inRange .U64 (x+1) = true := by
  rw [between] at bounded ⊢
  omega

theorem justified : WindowRows.Valid increment := by
  intro p m ρ facts
  have small := facts _ (show accepted.range .U64 ∈ increment.premises from .head _)
  have cmp := facts _ (show below.eq (.test false (accepted.lt (.int (high .U64)))) ∈
    increment.premises from .tail _ (.head _))
  have on := facts _ (show below.eq .yes ∈ increment.premises from .tail _ (.tail _ (.head _)))
  simp only [Term.eq,Term.holdsEq,Term.valTest] at cmp on
  have bound := (judgedYes (P := (accepted.lt (.int (high .U64))).holds p ρ)).mp (cmp.symm.trans on)
  simp only [increment,Term.range,Term.and,Term.le,Term.lt,Term.holdsAnd,Term.holdsLe,
    Term.holdsLt,Term.valInt,Term.valBin,Image.numInt,numeric] at small bound ⊢
  exact (between _ _).mp (safe _ ((between _ _).mpr small) bound)

theorem valid [Meaning] {p : Schema.Program} {g : Obligation} (ok : applies g increment = true) :
    g.Valid p := by
  simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro ρ _ hyps
  rw [← ok.1]
  exact justified p ρ (fun h mem => hyps h (ok.2 h mem))

def matchesRow (g : Obligation) : Bool :=
  decide (g.site = some 47 ∧ g.cls = .overflow ∧ g.binders.length = 45 ∧ g.hyps.length = 69 ∧
    g.binders[34]? = some ⟨34,.Int .U64,.version 22 1⟩ ∧
    g.binders[44]? = some ⟨44,.Bool,.version 29 0⟩) && applies g increment

def route (p : Schema.Program) (f : Func) : Bool :=
  (Goal.goals p f).isNone && (HostQuestions.walk p f none).isNone

def verify (p : Schema.Program) : Bool :=
  p.package == "echo" && p.entry == some 10 &&
  ((p.fns[10]?).any fun f => f.name.modName == "main" && f.name.name == "main" &&
    route p f && ((HostQuestions.goals p f).any fun rows =>
      match rows with | [g] => matchesRow g | _ => false)) &&
  ((p.fns[14]?).any fun f => f.name.modName == "main" && f.name.name == "main::{closure#0}" &&
    route p f && (HostQuestions.goals p f).any List.isEmpty)

structure Rows (p : Schema.Program) : Prop where
  entry : p.entry = some 10
  main : ∃ f g, p.fns[10]? = some f ∧ route p f = true ∧
    HostQuestions.goals p f = some [g] ∧ g.site = some 47 ∧ g.cls = .overflow ∧
    matchesRow g = true ∧ ∀ [m : Meaning], @Obligation.Valid m p g
  closure : ∃ f, p.fns[14]? = some f ∧ route p f = true ∧ HostQuestions.goals p f = some []

theorem verified {p : Schema.Program} (ok : verify p = true) : Rows p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨_,entry⟩,f,fn,⟨_,path⟩,rows,run,recv⟩,c,cn,⟨_,projection⟩,_,empty,rfl⟩ := ok
  split at recv <;> try contradiction
  rename_i g
  have check := recv
  simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨entry,⟨f,g,fn,path,run,check.1.1,check.1.2.1,recv,by intro m; exact @valid m p g check.2⟩,
    ⟨c,cn,projection,empty⟩⟩

#print axioms justified
#print axioms valid
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.EchoMainRows
