import GateRawTyped
import HostWP

/-! Distinguish host calls from steps of the ordinary engine. A host
    intrinsic with a body is rejected by the additional declaration check.
    No marked instruction in a successful ordinary step remains. -/
namespace Makoto.S1.GateRaw.Drive
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def bodyless (p : Schema.Program) : Bool :=
  p.fns.all fun g => match g.intrinsic with
    | some (.Host _) => g.body.isNone
    | _ => true

variable {p : Schema.Program} {f g : Func} {i : Nat} {op : Schema.HostOp}
  {s : Calls.State} {d : Calls.Change} {k : StmtKind} {obs : Obs}
  {t out : Store} {w u : World} {r : Host.Reply}

theorem noBody (all : bodyless p = true) (at' : p.fns[i]? = some g)
    (tag : g.intrinsic = some (.Host op)) : g.body = none := by
  have ok := List.all_eq_true.mp all g (List.mem_of_getElem? at')
  simp [tag] at ok
  exact ok

private theorem blocked (all : bodyless p = true) (at' : p.fns[i]? = some g)
    (tag : g.intrinsic = some (.Host op)) (dst : Option Nat) (args : List Schema.Arg)
    (ghosts : List Schema.Spec) :
    Calls.reach p s dst i args ghosts = .error .invalid := by
  have no := noBody all at' tag
  have heap : Calls.opOf g = none := by simp [Calls.opOf,no,tag]
  have print : Calls.output g dst args ghosts = none := by
    unfold Calls.output
    split
    · rfl
    · simp only [tag,Option.bind_eq_bind]
      apply (show ∀ x : Option Unit, x.bind (fun _ => (none : Option Calls.Output)) = none from by intro x; cases x <;> rfl)
  have read : Calls.readTarget g dst args ghosts = false := by
    simp [Calls.readTarget,Calls.byteDecl,no,heap,tag]
  have sig : Calls.signature g = false := by simp [Calls.signature,no]
  have call : Calls.call p s dst i args ghosts = .error .invalid := by
    simp only [Calls.call,at',must,bind,Except.bind,sig]
    rfl
  simp only [Calls.reach,at',must,bind,Except.bind,heap,print,read,Bool.false_eq_true,ite_false,call]

theorem unmarked (all : bodyless p = true) (did : Calls.perform p s k = .ok d) :
    Machine.marked p k = false := by
  cases k <;> try rfl
  case Call dst callee args ghosts =>
    cases callee <;> try rfl
    rename_i index
    cases found : p.fns[index]? with
    | none => simp [Machine.marked,found]
    | some decl =>
      cases tag : decl.intrinsic with
      | none => simp [Machine.marked,found,tag]
      | some intr =>
        cases intr <;> simp [Machine.marked,found,tag]
        rw [Calls.perform] at did
        have bad := blocked (s := s) all found tag dst args ghosts
        simp only [bad,bind,Except.bind] at did
        split at did <;> try contradiction
        split at did <;> contradiction

theorem plain {ks : Stack} (all : bodyless p = true)
    (did : effectAt Raw.source Calls.engine p f s ks = .ok d) :
    Machine.Plain Raw.source p ks := by
  match ks with
  | [] | .loop .. :: _ => trivial
  | .block x :: tail =>
    intro stmt next found
    rw [effectAt,found] at did
    exact unmarked all did

theorem liftOrdinary {ks : Stack} (all : bodyless p = true)
    (did : effectAt Raw.source Calls.engine p f s ks = .ok d) (tape : Machine.Tape obs) :
    effectAt Raw.source (Machine.engine obs) p f ⟨s,w,tape⟩ ks =
      .ok ⟨⟨d.data,w,tape⟩,d.advice,d.result⟩ := by
  rw [Machine.unchanged _ (plain all did)]
  change Machine.ordinary _ (effectAt _ _ _ _ s _) = _
  rw [did]
  rfl

theorem liftHost (main : p.fns[5]? = some f)
    (ran : HostLive.step p f GateLive.kind obs t w r = some (out,u)) (tail : Machine.Tape obs) :
    ∃ (tape : Machine.Tape obs) (site : HostLive.Site),
      Machine.check p (frame t) GateLive.kind = some (f,site) ∧
      (tape 0 site).val = r ∧ Machine.tail tape = tail ∧
      Machine.perform p ⟨frame t,w,tape⟩ GateLive.kind = .ok {data := ⟨frame out,u,tail⟩} := by
  cases prep : prepare p f t GateLive.kind with
  | none => simp [HostLive.step,prep] at ran
  | some site =>
    have checked : Machine.check p (frame t) GateLive.kind = some (f,site) := by
      simp [Machine.check,frame,main,prep,Machine.writable,guard]
    have allowed := ((completed prep).mp ran).1
    obtain ⟨tape,first,rest⟩ := Machine.extend allowed tail
    refine ⟨tape,site,checked,first,rest,?_⟩
    rw [← first] at ran
    rw [← rest]
    exact Machine.host checked ran

end Makoto.S1.GateRaw.Drive
