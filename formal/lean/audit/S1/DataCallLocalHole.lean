import DataCallLocalContexts
import DataCallContextBytes

/-! Extend the two-index exchange with one unused usize temporary.
    Its symbolic value stays in the context while the actual slot is
    empty. Only slots 1 and 2 are needed to justify the call. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local
open Schema Goal
open Exchange (cfg code swap span wordTy)
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

namespace Hole

def caller : Func :=
  {Exchange.caller with locals := Exchange.caller.locals ++ [⟨.Temp 2,wordTy,false,false,span⟩]}
def program : Program := {Exchange.program with fns := [swap,caller]}
def call : Point :=
  {Exchange.call with sym := {cur := [none,some (.int 0),some (.int 1),some (.int 42)]}}

def extend (s : Store) := {s with locals := s.locals ++ [empty]}
abbrev startStore := extend Exchange.startStore
abbrev firstStore := extend Exchange.firstStore
abbrev callStore := extend Exchange.callStore
def run (b : Budget) (m : Store) := boot caller 1 m b

theorem accepted : accepts places program = true := by cbv

theorem admissible : Static.Admissible program caller Exchange.values := by
  refine ⟨rfl,?_,Exchange.admissible.live,Exchange.admissible.distinct⟩
  rintro (_|i) v d h k
  · cases h; cases k; decide
  · simp [Exchange.values] at h

theorem valid [Meaning] : Local.Valid call program := by
  refine ⟨caller,rfl,rfl,?_⟩
  intro ρ _ _ t mem
  simp only [call,Exchange.call,List.mem_singleton] at mem
  subst t
  simp [Image.int]

theorem uninitialized : ¬ Initialized caller call.sym callStore := by
  intro init
  exact init 3 (.int 42) rfl rfl

theorem describes [Meaning] : Local.Describes call program caller callStore := by
  refine ⟨seed program [],?_,by simp [call],by simp [call]⟩
  rintro (_|_|_|_|i) t h
  · contradiction
  · cases h
    refine ⟨_,_,rfl,rfl,.int (by decide),.node rfl rfl ?_⟩
    rintro (_|i) <;> simp
  · cases h
    refine ⟨_,_,rfl,rfl,.int (by decide),.node rfl rfl ?_⟩
    rintro (_|i) <;> simp
  · cases h
    exact ⟨_,_,rfl,rfl,.int (by decide),.gap⟩
  · simp [call] at h

theorem prepared : prepare program caller Exchange.values = some startStore := by cbv

theorem first (b : Budget) :
    effectAt machine engine program caller (run b startStore) (cfg 0).live.stack =
    .ok {data := run b firstStore} := by cbv

theorem second (b : Budget) :
    effectAt machine engine program caller (run b firstStore) (cfg 1).live.stack =
    .ok {data := run b callStore} := by cbv

inductive At (b : Budget) : Config Window → State → Prop where
  | begin : At b (cfg 0) (run b startStore)
  | first : At b (cfg 1) (run b firstStore)
  | second : At b (cfg 2) (run b callStore)
  | returned (s : State) : At b (cfg 3) s

variable {b : Budget} {c : Config Window} {s : State} {d : Change}

theorem locate [Meaning] (atPc : At b c s) : Local.Located [call] program c s := by
  intro w k x next dst i xs ghosts f g top found kind fn idx
  cases atPc <;> cases top <;> cases found <;> cases kind
  cases fn
  cases idx
  refine ⟨?_,fun _ => ⟨call,by simp,rfl,rfl,rfl,rfl,describes⟩⟩
  intro op h need
  change some HeapOp.MemSwap = some op at h
  cases h
  contradiction

theorem preserve (atPc : At b c s) (go : Go machine engine program caller b c s d) :
    At b (step machine program b d.advice c).state d.data := by
  rcases go with ⟨ok,_,running,_⟩
  cases atPc with
  | begin =>
    rw [first] at ok
    cases ok
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,act]
    split <;> exact .first
  | first =>
    rw [second] at ok
    cases ok
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,act]
    split <;> exact .second
  | second =>
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,invoke,program,swap]
    repeat' split
    all_goals exact .returned _
  | returned =>
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan] at running
    repeat' split at running
    all_goals contradiction

def tracks [Meaning] (m : Store) (begins : Begins program 1 Exchange.values b caller c m) :
    Local.Tracks [call] program caller b c (boot caller 1 m b) := by
  obtain ⟨_,_,pc,_,start⟩ := begins
  have h : beginAt machine program 1 = some (cfg 0) := rfl
  rw [h] at pc
  rw [prepared] at start
  cases pc
  cases start
  exact ⟨At b,.begin,locate,preserve⟩

#print axioms uninitialized
#print axioms tracks
end Hole
end Makoto.S1.Raw.Full.Calls.Separation.Local
