import HostClosure
import EchoSharedEntry
import EchoFixedStep

/-! A checked worker call transfers the two live shared values into the
    fixed service footprint. This proves the first raw control transition
    and the closure's continuation if the service returns. -/
namespace Makoto.S1.HostLive.EchoClosure
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def types : List Schema.Ty :=
  [.Int .I64,.Shared EchoShared.mutex,.Shared EchoShared.atomic,.Int .U64]

def check (p : Schema.Program) : Bool :=
  Closure.accepts p 14 7 types && (p.fns[7]?).any (FixedSlots.check p)

def verify (bs : List UInt8) : Bool := (EchoLock.decode bs).any check

def handles (m a : Handle) : FixedSlots.Table Handle
  | 1 => some m
  | 2 => some a
  | _ => none

def residue (socket port : Int) : Frame
  | 0 => some (Value.num .i64 socket)
  | 3 => some (Value.num .u64 port)
  | _ => none

def callBody (args : List Arg) (a b : Span) : Raw.Block :=
  [⟨.Call none (.Fn 7) args [],0,a⟩,⟨.Return none,1,b⟩]

def caller (args : List Arg) (a b : Span) (pc : Nat) : Raw.Frame Raw.Window :=
  ⟨14,[.block ⟨callBody args a b,pc⟩],false,false⟩

variable {p : Schema.Program} {m a : Handle}

theorem supplied (m a : Handle) : FixedSlots.Supports [1,2] (handles m a) := by
  intro i
  match i with
  | 0 | 1 | 2 | _+3 => simp [handles]

theorem forward (ok : check p = true) (mutex : m.kind = .mutex) (atomic : a.kind = .atomic)
    (socket port : Int) :
    ∃ f g args x y, p.fns[14]? = some f ∧ p.fns[7]? = some g ∧
      Closure.contract f g types = true ∧ f.body = some (callBody args x y) ∧
      FixedSlots.check p g = true ∧ FixedSlots.Supports (FixedSlots.roots g) (handles m a) ∧
      Closure.relay (EchoShared.child m a socket port) args =
        some (EchoShared.child m a socket port,residue socket port) ∧
      Closure.dispose (EchoShared.child m a socket port) (Closure.plan types) =
        some (residue socket port) := by
  obtain ⟨accepted,shape⟩ := Bool.and_eq_true_iff.mp ok
  let xs : List Closure.Slot :=
    [.signed socket,.cell m (.Refined 2),.cell a (.Int .U64),.unsigned port]
  have ty : xs.map Closure.Slot.ty = types := by
    simp [xs,Closure.Slot.ty,mutex,atomic,types,EchoShared.mutex,EchoShared.atomic]
  rw [← ty] at accepted
  obtain ⟨f,g,args,x,y,src,dst,_,decl,code,_,send,clean⟩ := Closure.verified xs accepted
  rw [dst] at shape
  have initial : Closure.loaded xs = EchoShared.child m a socket port := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  have final : Closure.remaining xs = residue socket port := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  rw [ty] at decl
  rw [initial,final] at send
  rw [initial,final,ty] at clean
  have slots : FixedSlots.roots g = [1,2] := of_decide_eq_true (Bool.and_eq_true_iff.mp decl).2
  exact ⟨f,g,args,x,y,src,dst,decl,code,shape,slots.symm ▸ supplied m a,send,clean⟩

theorem start (ok : check p = true) (mutex : m.kind = .mutex) (atomic : a.kind = .atomic)
    (socket port : Int) (budget : Raw.Budget)
    (step : 1 ≤ budget.steps) (depth : 1 < budget.depth) :
    ∃ f g args x y body, p.fns[14]? = some f ∧ p.fns[7]? = some g ∧
      f.body = some (callBody args x y) ∧ g.body = some body ∧
      Closure.relay (EchoShared.child m a socket port) args =
        some (EchoShared.child m a socket port,residue socket port) ∧
      Raw.beginAt Raw.machine p 14 = some ⟨caller args x y 0,[],0⟩ ∧
      Raw.step Raw.machine p budget {} ⟨caller args x y 0,[],0⟩ =
        ⟨.call,.running,⟨Raw.start Raw.machine 7 body,[caller args x y 1],1⟩⟩ ∧
      FixedSlots.Active p g (handles m a) (Raw.start Raw.machine 7 body).stack ∧
      ∀ ticks, ticks < budget.steps →
        Raw.step Raw.machine p budget {} ⟨caller args x y 1,[],ticks⟩ =
          ⟨.ret,.returned,⟨caller args x y 2,[],ticks+1⟩⟩ := by
  obtain ⟨f,g,args,x,y,src,dst,_,code,safe,ready,send,_⟩ := forward ok mutex atomic socket port
  obtain ⟨body,found,active⟩ := FixedSlots.setup safe ready 7
  refine ⟨f,g,args,x,y,body,src,dst,code,found,send,?_,?_,active,?_⟩
  · simp [Raw.beginAt,src,code]
    rfl
  · have plan : Raw.plan p {} ⟨.Call none (.Fn 7) args [],0,x⟩ = .call 7 false false body := by
      simp [Raw.plan,Raw.invoke,dst,found]
    have first : Raw.machine.fetch ⟨callBody args x y,0⟩ =
        some (⟨.Call none (.Fn 7) args [],0,x⟩,⟨callBody args x y,1⟩) := rfl
    simp only [Raw.step,caller,Raw.dispatch,first,Raw.fetch,Raw.locking,Bool.false_and,
      Bool.false_eq_true,ite_false,show ¬ 0 + 1 > budget.steps by omega,plan,Raw.act,
      List.length_nil,show ¬ 0 + 1 ≥ budget.depth by omega]
  · intro ticks left
    have last : Raw.machine.fetch ⟨callBody args x y,1⟩ =
        some (⟨.Return none,1,y⟩,⟨callBody args x y,2⟩) := rfl
    simp only [Raw.step,caller,Raw.dispatch,last,Raw.fetch,Raw.locking,Bool.false_and,
      Bool.false_eq_true,ite_false,show ¬ ticks + 1 > budget.steps by omega]
    rfl

theorem fromBytes {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧ check p = true := by
  unfold verify at ok
  cases read : EchoLock.decode bs with
  | none => rw [read] at ok; contradiction
  | some p =>
    rw [read] at ok
    rw [EchoLock.decodeExact] at read
    exact ⟨p,Raw.uniqueAt read,ok⟩

#print axioms forward
#print axioms start
#print axioms fromBytes
end Makoto.S1.HostLive.EchoClosure
