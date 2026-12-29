import HostConditionFunction

/-! Replay a finite trace of ordinary instructions under a fresh input
    oracle and extra call depth. Host and intrinsic effects are refused. -/
namespace Makoto.S1.HostLive.LocalReplay
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def plain (p : Schema.Program) : StmtKind → Bool
  | .Call dst (.Fn i) args ghosts =>
    (p.fns[i]?).any fun g => (Calls.opOf g).isNone &&
      (Calls.output g dst args ghosts).isNone && !(Calls.readTarget g dst args ghosts)
  | .Let .. | .Assign .. | .Ghost .. | .If .. | .Return .. | .Drop .. => true
  | _ => false

def localAt (p : Schema.Program) : Spine Window → Bool
  | .block x :: _ => ((machine.fetch x).map fun xs => plain p xs.1.kind).getD true
  | _ => false

def liftState (s : Calls.State) (u : Calls.Oracle) (r : Nat) : Calls.State :=
  {s with input := u, room := s.room + r}

def liftReply (d : Calls.Change) (u : Calls.Oracle) (r : Nat) : Calls.Change :=
  {d with data := liftState d.data u r}

variable {p : Schema.Program} {s : Calls.State} {k : StmtKind} {d : Calls.Change}
  {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
  {t : Store} {v : Full.Value} {f : Func} {sp : Spine Window}

private theorem reached (ok : plain p (.Call dst (.Fn i) args ghosts) = true)
    (act : Calls.reach p s dst i args ghosts = .ok d) (u : Calls.Oracle) (r : Nat) :
    Calls.reach p (liftState s u r) dst i args ghosts = .ok (liftReply d u r) := by
  simp only [plain,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at ok
  obtain ⟨g,idx,⟨op,output⟩,input⟩ := ok
  simp only [Calls.reach,idx,must,bind,Except.bind,op,output,input,Bool.false_eq_true,ite_false] at act ⊢
  change Calls.call _ _ _ _ _ _ = _ at act ⊢
  simp only [Calls.call,bindOk,mustOk,reqOk,pureOk,Prod.exists,decide_eq_true_eq] at act ⊢
  obtain ⟨a,fn,z,sig,vs,looks,back,mem,loan,w,steady,q,depth,rfl⟩ := act
  refine ⟨a,fn,z,sig,vs,looks,back,mem,loan,w,steady,q,?_,?_⟩
  · simp only [liftState]; omega
  · simp only [liftState,liftReply]
    rw [show s.room + r - 1 = s.room - 1 + r by omega]

private theorem returned (act : Calls.answer p s t v = .ok d) (u : Calls.Oracle) (r : Nat) :
    Calls.answer p (liftState s u r) t v = .ok (liftReply d u r) := by
  cases save : s.saved with
  | nil =>
    simp only [Calls.answer,save,liftState] at act ⊢
    cases act
    rfl
  | cons up rest =>
    simp only [Calls.answer,save,liftState,bindOk,mustOk,reqOk,pureOk,Prod.exists] at act ⊢
    obtain ⟨g,fn,outs,mem,collect,z,check,w,resume,rfl⟩ := act
    exact ⟨g,fn,outs,mem,collect,z,check,w,resume,by
      simp only [liftReply,liftState]; rw [Nat.add_right_comm s.room r 1]⟩

private theorem performs (ok : plain p k = true) (act : Calls.perform p s k = .ok d)
    (u : Calls.Oracle) (r : Nat) :
    Calls.perform p (liftState s u r) k = .ok (liftReply d u r) := by
  simp only [Calls.perform,bindOk,mustOk,reqOk] at act ⊢
  obtain ⟨g,fn,z,allowed,did⟩ := act
  refine ⟨g,fn,z,allowed,?_⟩
  cases k <;> try contradiction
  case Call dst callee args ghosts =>
    cases callee <;> try contradiction
    exact reached ok did u r
  case Return a =>
    cases a <;> simp only [bindOk,Prod.exists] at did ⊢
    all_goals
      obtain ⟨v,t,oper,ans⟩ := did
      exact ⟨v,t,oper,returned ans u r⟩
  all_goals
    simp only [bindOk,pureOk] at did ⊢
    obtain ⟨e,step,rfl⟩ := did
    exact ⟨e,step,rfl⟩

theorem effect (ok : localAt p sp = true)
    (act : effectAt machine Calls.engine p f s sp = .ok d) (u : Calls.Oracle) (r : Nat) :
    effectAt machine Calls.engine p f (liftState s u r) sp = .ok (liftReply d u r) := by
  match sp with
  | [] | .loop .. :: _ => contradiction
  | .block x :: _ =>
    rw [localAt] at ok
    rw [effectAt] at act ⊢
    cases atX : machine.fetch x with
    | none =>
      rw [atX] at act
      cases act
      rfl
    | some pair =>
      rw [atX] at ok act
      exact performs ok act u r

variable {b b' : Budget} {c : Config Window} {a : Advice}

theorem control (ok : localAt p c.live.stack = true)
    (room : spent machine b c = false) (more : spent machine b' c = false)
    (depth : b.depth ≤ b'.depth)
    (done : (Raw.step machine p b a c).status = .running ∨
      (Raw.step machine p b a c).status = .returned) :
    Raw.step machine p b' a c = Raw.step machine p b a c := by
  rw [Raw.step,Raw.step] at *
  cases stack : c.live.stack with
  | nil => rw [stack] at ok; contradiction
  | cons x tail =>
    cases x with
    | loop => rw [stack] at ok; contradiction
    | block x =>
      simp only [stack,dispatch] at done
      rw [dispatch,dispatch]
      cases fetchAt : machine.fetch x with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [spent,stack,fetchAt,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room more
        have one : ¬ c.ticks + 1 > b.steps := by omega
        have two : ¬ c.ticks + 1 > b'.steps := by omega
        simp only [fetchAt,fetch,one,two,ite_false] at done ⊢
        split <;> try rfl
        rename_i notLock
        rw [if_neg notLock] at done
        cases op : plan p a stmt <;> try rfl
        simp only [op,act] at done ⊢
        split at done
        · rcases done with h|h <;> contradiction
        · rename_i deep
          rw [if_neg (by omega),if_neg deep]

#print axioms effect
#print axioms control
end Makoto.S1.HostLive.LocalReplay
