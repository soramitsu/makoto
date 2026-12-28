import EchoRecordLogic
import EchoRecordShape

/-! Check the record routine independently of which functions call it.
    Its three inputs need only have the declared representations. The
    output satisfies the real refinement even on an unordered input. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full Raw.Full.Goal Raw.Full.Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {g : Func} {vs : List Value}

def accept (p : Schema.Program) (g : Func) : Bool :=
  (StatsRefinement.recognize p 2).any (fun l => decide (l = layout)) &&
    Counter.declared layout 2 g && typeCheck g && (g.body.bind recordSpans).isSome

theorem check (yes : accept p g = true) :
    Local p g ∧ Counter.declared layout 2 g = true ∧ ∃ sp, g.body = some (code sp) := by
  simp only [accept,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists,Option.bind_eq_some_iff] at yes
  obtain ⟨⟨⟨⟨_,decl,rfl⟩,valid⟩,slots⟩,sp,xs,body,shape⟩ := yes
  unfold typeCheck at slots
  split at slots <;> try contradiction
  rw [recordExact shape] at body
  exact ⟨⟨decl,(Counter.parts valid).params,by assumption⟩,valid,sp,body⟩

theorem argumentsOf (ok : Local p g) (decl : Counter.declared layout 2 g = true)
    (suit : Suits p g vs) :
    ∃ r s x y, vs = Counter.args layout r s x y ∧ Word r ∧ Word s ∧ Word x ∧ Word y := by
  have len : vs.length = 3 := by rw [suit.count,ok.params]; rfl
  obtain ⟨d,u,v,tail,slots,dt,ut,vt⟩ := (Counter.parts decl).slots
  match vs with
  | [pair,a,b] =>
    have datum := suit.typed 0 pair d rfl (by rw [slots]; rfl)
    have first := suit.typed 1 a u rfl (by rw [slots]; rfl)
    have last := suit.typed 2 b v rfl (by rw [slots]; rfl)
    rw [dt] at datum
    rw [ut] at first
    rw [vt] at last
    obtain ⟨r,s,rfl,hr,hs⟩ := (StatsRefinement.typed_iff ok.stats).mp datum
    cases first with
    | gap bad => contradiction
    | number hx =>
      cases last with
      | gap bad => contradiction
      | number hy => exact ⟨r,s,_,_,rfl,hr,hs,hx,hy⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem validResult (ok : known p) {r s x y : Int}
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    StatsRefinement.Valid p 2 (recValue r s x y) := by
  apply (StatsRefinement.pair_iff ok).mpr
  have ar := (StatsRefinement.range ok).mp hr
  have as' := (StatsRefinement.range ok).mp hs
  have ax := (StatsRefinement.range ok).mp hx
  have ay := (StatsRefinement.range ok).mp hy
  rw [StatsRefinement.range ok,StatsRefinement.range ok]
  unfold top
  constructor
  · omega
  constructor <;> omega

def Executes (p : Schema.Program) (g : Func) (sp : Spans) : Prop :=
  ∀ r s x y, Word r → Word s → Word x → Word y →
    ∃ t, Exec p g (prefixCode sp) (initial r s x y) t 23 ∧ t.locals[0]? = some (recValue r s x y)

theorem ruleOf [Meaning] (ok : Local p g) (decl : Counter.declared layout 2 g = true)
    {sp : Spans} (body : g.body = some (code sp)) (runs : Executes p g sp) :
    Composed.BodyRule p g := by
  intro Q L block args entry _ suit _ post _ _ _ n
  rw [body] at entry
  cases entry
  obtain ⟨r,s,x,y,rfl,hr,hs,hx,hy⟩ := argumentsOf ok decl suit
  obtain ⟨t,exec,root⟩ := runs r s x y hr hs hx hy
  have length : g.locals.length = 18 := by have sz := congrArg List.length ok.locals; rw [List.length_map] at sz; exact sz
  have start : loaded g (Counter.args layout r s x y) = initial r s x y := by
    unfold loaded
    rw [length]
    rfl
  have final : slot t 0 = StatsRefinement.value layout (min (r+x) top)
      (min (s+y) (min (r+x) top)) := by rw [slot,root]; rfl
  have result : Q t Full.unit := post _ _ ((Counter.promises decl final).mpr
    ⟨rfl,by omega,rfl⟩)
  rw [start]
  refine exec.logic L (rest := [⟨.Return none,23,sp 23⟩]) (machine.init _) ?_ n
  intro w view j
  obtain ⟨_,found,_⟩ := viewed view
  have returned : Calls.inside g t (.Return none) = .ok {data := t,result := some Full.unit} := rfl
  refine instruct found (by simp) (by simp [returned]) (by simp [returned]) ?_
  intro d v ran out _
  rw [returned] at ran
  cases ran
  cases out
  exact result

end Makoto.S1.EchoLock.Record
