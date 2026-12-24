import LoanVacancyRestore
import BorrowSequenceGate

/-! Vacancy for calls within every ranked borrower's body. Record only
what the concrete invocation held and returned. The old caller is a
proof witness, never a runtime argument to the continuation. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner
open Sequence (Orders Block)
set_option autoImplicit false
set_option maxHeartbeats 8000000

structure Event where
  caller : Nat
  site : Nat
  plan : Mixed.Plan
  held : Frame
  entry : Frame
  reply : Frame
  resumed : Frame

abbrev Result := Option (Frame × List Event)

def stage (s : Frame) (p : Mixed.Plan) : Option (Frame × Frame) := do
  let (base,entry) ← Mixed.prepare s p
  return (Vacancy.erase p.loans base,entry)

/-- Preorder trace. The held caller contains no direct exclusive roots.
A nested return restores that frame before the next local instruction. -/
def walk (call : Nat → Frame → Result) (order : Orders) (i : Nat) : Block → Frame → Result
  | .done xs,s => return (← Regions.Core.run i xs s,[])
  | .call xs site p rest,s => do
    let before ← Regions.Core.run i xs s
    let (held,entry) ← stage before p
    let (out,sub) ← call p.id entry
    let resumed ← Mixed.finish {p with loans := order i site p.loans} held out .unit
    let (t,tail) ← walk call order i rest resumed
    return (t,⟨i,site,p,held,entry,out,resumed⟩ :: sub ++ tail)

def simulate (d : Sequence.Env) (order : Orders) : Nat → Nat → Frame → Result
  | 0,_,_ => none
  | n+1,i,s => do
    let _ ← d.lookup i
    walk (simulate d order n) order i (d.code i) s

structure ValidEvent (d : Sequence.Env) (e : Event) : Prop where
  rank : d.rank e.plan.id < d.rank e.caller
  source : ∃ f g s, d.lookup e.caller = some f ∧ d.lookup e.plan.id = some g ∧
    Checked (ctx d.toWorld f g) e.plan s ∧ stage s e.plan = some (e.held,e.entry) ∧
    Starts d.toWorld g e.entry ∧ Sequence.Final d e.plan.id g e.entry e.reply ∧
    Return e.plan s e.reply e.resumed
  vacant : ∀ l ∈ e.plan.loans, Vacancy.direct l = true → e.held l.place.root = none
  moved : ∀ i j, (i,.move j) ∈ e.plan.values →
    e.held j = none ∧ e.resumed j = none ∧ (e.entry i).isSome
  bound : ∀ l ∈ e.plan.loans, (e.entry l.formal).isSome
  writes : ∀ gs, e.plan.loans.Perm gs →
    Mixed.finish {e.plan with loans := gs} e.held e.reply .unit = some e.resumed

variable {d : Sequence.Env} {i site : Nat} {f g : Proc} {p : Mixed.Plan}
  {s out resumed : Frame}

theorem valid_event (caller : d.lookup i = some f) (target : d.lookup p.id = some g)
    (rank : d.rank p.id < d.rank i)
    (checked : Checked (ctx d.toWorld f g) p s)
    (entry : Starts d.toWorld g (arguments p s))
    (modes : matchesFormals p.loans g.formals = true)
    (final : Sequence.Final d p.id g (arguments p s) out)
    (back : Return p s out resumed) :
    ValidEvent d ⟨i,site,p,Vacancy.erase p.loans (Mixed.caller s p),arguments p s,out,resumed⟩ := by
  have init : stage s p = some (Vacancy.erase p.loans (Mixed.caller s p), arguments p s) := by
    simp [stage,checked.bindings.1]
  refine ⟨rank,⟨f,g,s,caller,target,checked,init,entry,final,back⟩,
    fun _ mem yes => Vacancy.vacant mem yes,?_,?_,?_⟩
  · intro j k mem
    have moved : p.moved k = true :=
      List.any_eq_true.mpr ⟨_,mem,by simp [Mixed.moving]⟩
    obtain ⟨_,_,posted,gone⟩ := back.transfers _ _ mem
    refine ⟨?_,gone,?_⟩
    · simp [Vacancy.erase,Mixed.caller,moved]
    simp [posted]
  · intro l mem
    obtain ⟨_,_,put⟩ := checked.bindings.2.loans _ mem
    simp [put]
  · intro gs perm
    obtain ⟨_,_,_,snap⟩ := Mixed.prepared checked.bindings.1
    have replies := (checked.replies final.typed (final.returns.reindex modes)).1
    have ready := (pending snap replies).reorder perm
    have eq : restore out gs (Vacancy.erase p.loans (Mixed.caller s p)) =
        restore out gs (Mixed.caller s p) := by
      rw [Vacancy.permute perm,Vacancy.restore_same ready]
    simpa only [Mixed.finish,eq] using back.orders _ perm

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner
