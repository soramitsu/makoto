import HostMutexPrefix

/-! Replay a path without allocation under a different allocation
    oracle, fresh identity supply and host stream. Only the answers
    actually read at the visited sites have to agree. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
open Schema Raw.Full HostLive
open HostLive.StaticFlow.CellStep.Mutex (independent)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Tape := Machine.Tape emptyObs
abbrev Ctrl := Raw.Config Raw.Window
abbrev Stack := Raw.Spine Raw.Window
abbrev Log := List (HostLive.Site × Host.Reply)
abbrev Change := HostBox.Change emptyObs

def Matches : Log → Tape → Prop
  | [],_ => True
  | (a,r)::xs,rs => (rs 0 a).val = r ∧ Matches xs (Machine.tail rs)

def observed (p : Schema.Program) (s : Memory) (k : StmtKind) (xs : Log) : Log :=
  if Machine.marked p k then
    match Machine.check p s.host.calls k with
    | some (_,a) => (a,(s.host.tape 0 a).val)::xs
    | none => xs
  else xs

def record (p : Schema.Program) (s : Memory) (xs : Log) : Stack → Log
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (stmt,_) => observed p s stmt.kind xs
    | none => xs
  | _ => xs

def load (s : Memory) (rs : Tape) (i : Nat) (stock : List Nat) : Memory :=
  ⟨{s.host with tape := rs},i,stock⟩

def next (rs : Tape) (seen : Log) (after : Log) : Tape :=
  if seen.length = after.length then rs else Machine.tail rs

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {s : Memory} {k : StmtKind}
    {xs : Log} {stack : Stack} {d : Change} {rs : Tape} {i : Nat} {stock : List Nat}

private theorem perform (plain : HostReserve.marked p k = false) (box : HostBox.marked p k = false)
    (ran : HostReserve.perform grant p s k = .ok d) (same : Matches (observed p s k xs) rs) :
    let ts := next rs (observed p s k xs) xs
    Matches xs ts ∧ HostReserve.perform o p (load s rs i stock) k =
      .ok {d with data := load d.data ts i stock} := by
  simp only [HostReserve.perform,plain,Bool.false_eq_true,if_false,HostBox.perform,box,
    Machine.perform,observed,load] at ran same ⊢
  by_cases host : Machine.marked p k = true
  · simp only [host,if_true] at ran same ⊢
    split at ran <;> try contradiction
    rename_i g a checked
    simp only [checked,Matches,next,List.length_cons,Nat.succ_ne_self,if_false] at same ⊢
    rw [same.1]
    split at ran <;> try contradiction
    cases ran
    exact ⟨same.2,rfl⟩
  · simp only [if_neg host,next,if_true,Machine.ordinary] at ran same ⊢
    split at ran <;> try contradiction
    cases ran
    exact ⟨same,rfl⟩

theorem effect (plain : independent p stack = true)
    (ran : effectAt Raw.machine driver p f s stack = .ok d)
    (same : Matches (record p s xs stack) rs) :
    let ts := next rs (record p s xs stack) xs
    Matches xs ts ∧ effectAt Raw.machine (HostReserve.engine emptyObs o) p f
      (load s rs i stock) stack = .ok {d with data := load d.data ts i stock} := by
  cases stack with
  | nil => contradiction
  | cons h tail =>
    cases h with
    | block w =>
      cases fetched : Raw.machine.fetch w with
      | none =>
        simp only [effectAt,record,fetched,next,if_true] at ran same ⊢
        cases ran
        exact ⟨same,rfl⟩
      | some pair =>
        obtain ⟨stmt,u⟩ := pair
        simp only [StaticFlow.CellStep.Mutex.independent,effectAt,record,fetched,Bool.and_eq_true,Bool.not_eq_true'] at plain ran same ⊢
        exact perform plain.1 plain.2 ran same
    | loop l ph first =>
      cases ph with
      | head =>
        simp only [effectAt,driver,HostReserve.engine,HostBox.engine,Machine.engine,record,
          next,if_true,load,Machine.ordinary] at ran same ⊢
        split at ran <;> try contradiction
        cases ran
        exact ⟨same,rfl⟩
      | top | body =>
        cases ran
        simp only [record,next,if_true]
        exact ⟨same,rfl⟩

#print axioms effect
end Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
