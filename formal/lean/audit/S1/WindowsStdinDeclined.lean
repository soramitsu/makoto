import WindowsStdinFork

/-! A declined task has no worker. Transport its actual switch and drive,
    retaining the decoded caller, the declined transfer and its result. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {s t : Calls.State} {cfg last : Raw.Config Raw.Window}
    {b : Raw.Budget} {slot j : Nat} {x : System Raw.Window Raw.Full.Value}
    {r : Declined.Receipt Raw.Window}

def receiptInput (r : Declined.Receipt Raw.Window) (i : Calls.Oracle) :
    Declined.Receipt Raw.Window :=
  {r with
    before := {r.before with input := i}
    capture := transferInput r.capture i
    out := withInput r.out i}

theorem guardedInput (ok : guarded Raw.machine p f b 0 cfg s slot = some (last,t))
    (i : Calls.Oracle) :
    guarded Raw.machine p f b 0 cfg {s with input := i} slot =
      some (last,{t with input := i}) := by
  simp only [guarded,Floor.scan] at ok ⊢
  split at ok <;> try contradiction
  rename_i yes
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  exact if_pos yes

theorem declinedInput (shut : quiet p = true)
    (ok : Declined.check Raw.machine p b x s false 0 j = some r)
    (i : Calls.Oracle) : Declined.check Raw.machine p b x {s with input := i} false 0 j =
      some (receiptInput r i) := by
  obtain ⟨caller,path,done⟩ := Declined.verified ok
  unfold Declined.check
  rw [path.live]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟩,path.room,⟨⟩,.inl trivial,r.caller,caller,r.start,path.atFork,
    transferInput r.capture i,siteInput path.read i,
    (r.branch,{r.before with input := i}),guardedInput path.early i,
    r.slot,path.choice,⟨⟩,path.fits,?_⟩
  dsimp only
  rw [driveInput shut done i]
  rfl

#print axioms guardedInput
#print axioms declinedInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
