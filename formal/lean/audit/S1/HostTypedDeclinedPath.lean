import HostTypedDeclinedSwitch

/-! A failed allocation request and a saturated task pool both decline
    a fork. In either case all other stacks are unchanged. -/
namespace Makoto.S1.Cooperative.Network.Typed.Declined
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg mid : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s m : Calls.State} {tr : Spawn.Transfer} {slot n j : Nat} {grant : Bool}
    {codes : Codes Raw.Full.Value}


def blocked (pool : Pool Raw.Full.Value) (grant : Bool) :=
  grant = false ∨ 4096 ≤ (liveOthers pool).length + 1

def following (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (x : System C Raw.Full.Value) (cfg : Raw.Config C) (grant : Bool) :=
  (Fork.event cur p b x.pool cfg (Fork.request grant)).state

def notified (x : System C Raw.Full.Value) := Network.answer x.pool (.handle none)

structure Path (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (x : System C Raw.Full.Value) (grant : Bool) (cfg mid : Raw.Config C)
    (s m : Calls.State) (tr : Spawn.Transfer) (n slot : Nat) : Prop where
  live : x.pool.stop = .live
  atFork : x.stack x.pool.current.id = some cfg
  room : x.pool.spent + 1 ≤ b.steps
  denied : blocked x.pool grant
  read : Spawn.atSite cur p cfg s = some tr
  early : Fork.Protected cur p f b n (following cur p b x cfg grant)
    (Spawn.decline tr) mid m tr.dst
  choice : switchSlot cur p mid m tr = some slot
  fits : mid.ticks + 1 ≤ b.steps

theorem Path.forked (path : Path cur p f b x grant cfg mid s m tr n slot)
    (code : Codes Raw.Full.Value) :
    tick cur p b code x (Fork.request grant) =
      active (notified x) x.stack (following cur p b x cfg grant) := by
  have op := (Spawn.checked path.read).command
  obtain ⟨pool,hit,others⟩ := Fork.forked (a := Fork.request grant) (codes := code)
    path.live path.atFork op rfl path.room
  have time := (Fork.issued (a := Fork.request grant) (cur := cur) (p := p)
    (cfg := cfg) (.inl ⟨tr.fid,op⟩) rfl path.room).1
  have denied : ¬ (grant = true ∧ (liveOthers x.pool).length + 1 < 4096) := by
    rintro ⟨yes,low⟩
    rcases path.denied with no | full
    · cases no.symm.trans yes
    exact Nat.not_lt.mpr full low
  have post : (tick cur p b code x (Fork.request grant)).pool =
      {(notified x) with spent := (following cur p b x cfg grant).ticks} := by
    rw [pool,spawn,if_neg]
    · rw [following,time]
      rfl
    · simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact denied
  have same : (tick cur p b code x (Fork.request grant)).stack =
      fun i => if i = (notified x).current.id then some (following cur p b x cfg grant)
        else x.stack i := by
    funext i
    split
    · rename_i eq
      subst i
      exact hit
    · rename_i ne
      rw [others i ne,post]
      simp [notified,Network.answer]
  exact congr (congrArg (@System.mk C Raw.Full.Value) post) same

def trace (grant : Bool) (xs : List Raw.Advice) :=
  Fork.request grant :: (xs.map (encode unit) ++ [noneArm])

theorem Path.replay (path : Path cur p f b x grant cfg mid s m tr n slot)
    (code : Codes Raw.Full.Value) :
    ∃ xs : List Raw.Advice, xs.length = n ∧
      run cur p b code x (trace grant xs) = active (notified x) x.stack (next cur p b mid) := by
  have live : (notified x).stop = .live := path.live
  obtain ⟨xs,len,_,done⟩ := Fork.localTrace Calls.lawful (plain _ _ _) path.early.live
    (notified x) x.stack live code unit
  have sw := activeRun (a := {arm := 1}) code (notified x) x.stack unit live
    (matched path.choice).command rfl rfl (arm path.choice path.fits).1
  refine ⟨xs,len,?_⟩
  unfold run at done
  simp only [trace,run,List.foldl_cons,List.foldl_append,path.forked code,done,
    noneArm,sw,List.foldl_nil,next]

#print axioms Path.forked
#print axioms Path.replay
end Makoto.S1.Cooperative.Network.Typed.Declined
