import HostTaskRetryEcho
import EchoParentCode

/-! Bind the period to the actual comparison, branch and continue.
    Check the callee directly in the decoded function table. -/
namespace Makoto.S1.Raw.Retry
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Budget} {c : Config Window} {l : Loop}
    {xs : List Window} {k : Spine Window} {t cost : Nat} {ds : List Advice}


open HostLive.StaticFlow.EchoParent (Spans loop loopOps loopExact kinds)

def socket (p : Schema.Program) : Bool :=
  match p.fns[25]? with
  | some f => match f.intrinsic,f.body with
    | some (.Host .Accept),none => true
    | _,_ => false
  | none => false

def recognize (bs : List UInt8) : Option (Schema.Program × Loop × Spans) := do
  let (p,l) ← checked bs
  guard (socket p)
  return (p,l,← loop (l.body.take 7))

variable {bs : List UInt8} {a : Spans}

theorem precise (ok : recognize bs = some (p,l,a)) :
    checked bs = some (p,l) ∧ kinds (l.body.take 7) = loopOps a ∧
    ∃ f, p.fns[25]? = some f ∧ f.intrinsic = some (.Host .Accept) ∧ f.body = none := by
  simp only [recognize,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,guard] at ok
  obtain ⟨⟨p,l⟩,src,_,host,_,ops,rfl,rfl,rfl⟩ := ok
  refine ⟨src,loopExact ops,?_⟩
  have yes : socket p = true := by split at host <;> simp_all
  unfold socket at yes
  split at yes <;> try contradiction
  rename_i f slot
  split at yes <;> try contradiction
  exact ⟨f,slot,by assumption,by assumption⟩

theorem period (ok : recognize bs = some (p,l,a)) (c : Config Window)
    (k : Spine Window) (t n depth : Nat) :
    let b : Budget := ⟨t+n*10,depth⟩
    (∀ u, Represents bs u ↔ u = p) ∧
    run machine p b (top c l k t) (repeatPath negative n) = (.running,top c l k b.steps) ∧
    ∀ xs, run machine p b (top c l k t) (repeatPath negative n ++ ({condition := false}::xs)) =
      (.abort .steps,top c l k (b.steps+1)) :=
  repeated (precise ok).1 c k t n depth


#print axioms precise
#print axioms period
end Makoto.S1.Raw.Retry
