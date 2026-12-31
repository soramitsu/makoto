import HostTypedDetachClones

/-! Run the two decoded clones and moves, then spawn the closure in
    the queue. The same caller cursor is obtained on denial. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

private theorem moving {stmt : Stmt} {site dst src : Nat}
    (read : EchoShared.instruction stmt = some (.move site dst src)) :
    decode p stmt = .ordinary := by
  unfold EchoShared.instruction at read
  split at read <;> try simp only [Option.some.injEq] at read
  all_goals try contradiction
  case h_3 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Prod.exists] at read
    obtain ⟨_,_,_,_,_,_,bad⟩ := read
    cases bad
  all_goals cases read; rfl

theorem firing {stmt : Stmt}
    (read : EchoShared.instruction stmt = some (.spawn 54 35 14 27 32 34 21)) :
    decode p stmt = .spawn 14 ∧
    ∃ span, stmt = ⟨.Spawn 35 14 [.Copy 27,.Move 32,.Move 34,.Copy 21],54,span⟩ := by
  unfold EchoShared.instruction at read
  split at read <;> try simp only [Option.some.injEq] at read
  all_goals try contradiction
  case h_3 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Prod.exists] at read
    obtain ⟨_,_,_,_,_,_,bad⟩ := read
    cases bad
  all_goals cases read; exact ⟨rfl,_,rfl⟩

def launchAnswers (v : V) (yes : Bool) :=
  [response v {},response v {},response v {},response v {},response v {} yes]

variable [DecidableEq V] {a z : Start} {yes : Bool} {xs : List (Network.Answer V)}
    {k site dst src : Nat} {ops : List EchoShared.Op}

private theorem copyMove (x : Context V) (v : V) (ok : EchoDetach.check p = true)
    (path : Visits p b a (.copy site dst k src :: ops) z)
    (which : k = 31 ∨ k = 32) (idx : Nat) (more : List EchoShared.Op)
    (next : ops = .move (site+1) idx dst :: more)
    (finish : ∀ y, Visits p b y more z →
      run Raw.machine p b codes (x.state c .start y.ctrl) xs = x.state c (result yes) z.ctrl) :
    run Raw.machine p b codes (x.state c .start a.ctrl)
      (response v {} :: response v {} :: xs) = x.state c (result yes) z.ctrl := by
  subst ops
  cases path with
  | cons stack hit code _ ran tail =>
    have first : command Raw.machine p a.ctrl = .ordinary := by
      simp only [command,stack,hit,Option.map_some,Option.getD_some]
      exact copy ok _ code which
    cases tail with
    | cons second fetched step _ active rest =>
      have next : command Raw.machine p (Raw.step Raw.machine p b {} a.ctrl).state = .ordinary := by
        change (Raw.step Raw.machine p b {} a.ctrl).state.live.stack = _ at second
        simp only [command,second,fetched,Option.map_some,Option.getD_some]
        exact moving step
      simp only [run,List.foldl_cons]
      rw [ordinary x .start v first rfl ran,ordinary x .start v next rfl active]
      exact finish _ rest

theorem launched (x : Context V) (v : V) (yes : Bool)
    (ok : EchoDetach.check p = true) (path : Visits p b a EchoShared.launch z)
    (starts : Raw.beginAt Raw.machine p 14 = some c) :
    run Raw.machine p b codes (x.state c .start a.ctrl) (launchAnswers v yes) =
      x.state c (result yes) z.ctrl := by
  apply copyMove x v ok path (.inr rfl) 32
    [.copy 52 33 31 17,.move 53 34 33,.spawn 54 35 14 27 32 34 21] rfl
  intro y tail
  apply copyMove x v ok tail (.inl rfl) 34 [.spawn 54 35 14 27 32 34 21] rfl
  intro w final
  cases final with
  | cons stack hit code _ ran rest =>
    cases rest
    have what : command Raw.machine p w.ctrl = .spawn 14 := by
      simp only [command,stack,hit,Option.map_some,Option.getD_some]
      exact (firing (p := p) code).1
    exact spawn x yes v what starts ran

#print axioms firing
#print axioms launched
end Makoto.S1.Cooperative.Network.Typed.Detach
