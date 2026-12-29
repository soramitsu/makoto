import HostCellPrefixGuard

/-! Count the bounded nested parser itself. The first two visits can
    finish. A third missing LF spends the final tick on the comparison
    before its branch. In particular the overflow sentinel cannot be
    returned by this worker on a full newline-free buffer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {o : Parser.Result}
    {lower : List (Raw.Frame Raw.Window)} {n t i : Nat} {m v : Mem}
    {h : Layout} {xs : List Int} {k j : Tail}


def Returns (o : Parser.Result) (t : Nat) :=
  ∃ c m, o = .returned c m ∧ c.ticks = t

def Stops (o : Parser.Result) :=
  ∃ c m, o = .limit c m ∧ c.ticks = 64 ∧ place Raw.machine c.live.stack = 11

def Timing (o : Parser.Result) (n : Nat) :=
  (n = 1 ∧ Returns o 50) ∨ (n = 2 ∧ Returns o 63) ∨ (3 ≤ n ∧ Stops o)

theorem finish (run : At p f o lower t [.block ⟨h.frame.code,4⟩] m) (enough : t < 64) :
    Returns o (t+1) := by
  let c := state lower t [.block ⟨h.frame.code,4⟩]
  have free : spent Raw.machine root.budget c = false := by simp [c,spent,state,root,enough]
  obtain ⟨_|n,ran⟩ := run
  · contradiction
  change Parser.run p f (n+1) c m = some o at ran
  rw [Parser.run] at ran
  simp only [free,Bool.false_eq_true,if_false] at ran
  split at ran <;> try contradiction
  rename_i u a eff
  have read : Raw.machine.fetch ⟨h.frame.code,4⟩ =
      some (⟨.Return (some (.Const (.Int "0" .Usize))),20,h.s20⟩,⟨h.frame.code,5⟩) := rfl
  have room : ¬ t+1 > root.budget.steps := Nat.not_lt_of_ge enough
  have unlocked : Raw.locking ⟨.Return (some (.Const (.Int "0" .Usize))),20,h.s20⟩ = false := rfl
  simp only [c,state,Raw.step,Raw.dispatch,read,Raw.fetch,unlocked,Bool.false_and,
    Bool.false_eq_true,if_false,room,Raw.plan] at ran
  cases fail : a.failed with
  | true => simp [fail,Raw.act,Raw.stop] at ran
  | false =>
    cases lower with
    | nil => simp [fail,Raw.act] at ran
    | cons w rest =>
      simp [fail,Raw.act] at ran
      exact ⟨_,_,ran.symm,rfl⟩

theorem short (ok : Index p f m xs i) (run : At p f o lower t (again h) m)
    (endAt : xs.length = i) (small : i < 4096) (room : t+8 ≤ 64) :
    Returns o (t+8) := by
  obtain ⟨a,path,s⟩ := decline (h := h) (first := false) ok run endAt (by omega)
  unfold Frame.Shape.outer at path
  have next := path.advance (by omega) (s.endTest s.value s.limit small) rfl (fun _ _ => rfl)
  have kept := s.keep (by decide : 2 < 13) (bitFree false)
  have bit13 := s.here (by decide : 2 ≤ 13) (by decide) (bit false)
  have test := next.choose (by omega) (kept.choose bit13 h.full []) rfl
  exact finish (h := h) (test.pop rfl) (by omega)

theorem one (ok : Index p f m xs i) {first : Bool} (run : At p f o lower t (guardAt h first) m)
    (inside : i < xs.length) (miss : 10 ∉ xs) (small : i < 4096) (room : t+13 ≤ 64) :
    ∃ u, At p f o lower (t+13) (again h) u ∧ Index p f u xs (i+1) := by
  obtain ⟨a,path,s⟩ := accept ok run inside small (by omega)
  exact visit s path inside miss small (by omega)

theorem clock (ok : Index p f m xs 0) (run : At p f o lower 29 (guardAt h true) m)
    (pos : 0 < xs.length) (miss : 10 ∉ xs) :
    Timing o xs.length := by
  obtain ⟨a,first,s⟩ := one ok run pos miss (by decide) (by decide)
  by_cases once : xs.length = 1
  · exact .inl ⟨once,short s first once (by decide) (by decide)⟩
  obtain ⟨b,second,u⟩ := one (h := h) (first := false) s first (by omega) miss (by decide) (by decide)
  by_cases twice : xs.length = 2
  · exact .inr (.inl ⟨twice,short u second twice (by decide) (by decide)⟩)
  obtain ⟨d,body,r⟩ := accept (h := h) (first := false) u second (by omega) (by decide) (by decide)
  obtain ⟨e,last,_⟩ := probe r body (by omega) miss (by decide)
  exact .inr (.inr ⟨by omega,_,_,last.cut rfl,rfl,rfl⟩)

#print axioms finish
#print axioms short
#print axioms one
#print axioms clock
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
