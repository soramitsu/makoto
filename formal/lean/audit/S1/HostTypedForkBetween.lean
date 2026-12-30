import HostTypedForkSwitch
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s t : Calls.State} {tr : Spawn.Transfer} {h : Rejoin.Handle} {id n : Nat}
    {codes : Codes Raw.Full.Value}

variable {mid : Raw.Config C} {m : Calls.State} {k : Nat}

/-- The waiting child does not run during local operations on either
    side of the parent's successful handle match. Both typed paths
    determine their own control choices. -/
theorem between (atQ : Here x cfg)
    (early : Raw.Full.Live cur Calls.engine p f b n cfg tr.parent mid m)
    (choice : Rejoin.select cur p mid m tr id = some h)
    (fits : mid.ticks + 1 ≤ b.steps)
    (late : Raw.Full.Live cur Calls.engine p f b k (enterArm cur p b mid) m last t)
    (code : Codes Raw.Full.Value) :
    ∃ xs : List (Network.Answer Raw.Full.Value), xs.length = n + 1 + k ∧
      LocalSteps cur p b code x xs ∧ Here (run cur p b code x xs) last := by
  obtain ⟨xs,len,steps,there⟩ := progress atQ Calls.lawful (plain cur p f) early code unit
  obtain ⟨one,switched⟩ := selectedStep choice there fits code
  obtain ⟨ys,count,tail,final⟩ := progress switched Calls.lawful (plain cur p f) late code unit
  refine ⟨xs ++ yesArm :: ys,by simp [len,count];omega,append steps ⟨one,tail⟩,?_⟩
  simp only [run,List.foldl_append,List.foldl_cons]
  exact final

def request (grant : Bool) : Network.Answer Raw.Full.Value :=
  {encode unit {} with allocation := grant}

def consume (id : Nat) : Network.Answer Raw.Full.Value :=
  {encode unit {} with arg := id}

def following (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (x : System C Raw.Full.Value) (cfg : Raw.Config C) :=
  (event cur p b x.pool cfg (request true)).state

structure Ready (x : System C Raw.Full.Value) (cfg : Raw.Config C) (b : Raw.Budget) : Prop where
  live : x.pool.stop = .live
  atFork : x.stack x.pool.current.id = some cfg
  room : x.pool.spent + 1 ≤ b.steps
  clear : x.pool.locks = []
  solo : x.pool.rest = []
  parent : x.pool.current.result = none
  fresh : x.pool.current.id < x.pool.next
  high : 1 < x.pool.next

theorem continues (ok : Spawn.atSite cur p cfg s = some tr)
    (start : Ready x cfg b) (code : Codes Raw.Full.Value) :
    Here (tick cur p b code x (request true)) (following cur p b x cfg) := by
  have op := (Spawn.checked ok).command
  obtain ⟨pool,hit,_⟩ := forked (a := request true) (codes := code)
    start.live start.atFork op rfl start.room
  have time := (issued (a := request true) (cur := cur) (p := p)
    (cfg := cfg) (.inl ⟨tr.fid,op⟩) rfl start.room).1
  simp only [Here,following,pool,time]
  simpa [spawn,request,save,answer,liveOthers,start.solo,start.live] using hit

#print axioms between
#print axioms continues
end Makoto.S1.Cooperative.Network.Typed.Fork
