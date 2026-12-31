import HostTypedForkComplete
import HostTypedRejoinSeparate
import HostTypedPrefix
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

variable {mid : Raw.Config C} {m : Calls.State} {k dst : Nat}

variable {x : System Raw.Window Raw.Full.Value} {cfg mid last : Raw.Config Raw.Window}
    {out : Calls.Good} {fuel : Nat}

variable {start : Raw.Config Raw.Window} {parent : Calls.Good}
    {j i fid : Nat} {args : List Raw.Full.Value} {store : Store} {seed : Seed}
    {input : Calls.Oracle} {bs : List UInt8}

theorem observed {z : System Raw.Window Raw.Full.Value}
    (ok : Exits 1 2 parent.value parent out z) :
    Exits 1 2 parent.value parent out (Network.observe Raw.machine z) := by
  obtain ⟨ret,time,log,one,two⟩ := ok
  exact ⟨ret,time,log,by simp [observe,one],by simp [observe,two]⟩

def Both (p : Schema.Program) (fid : Nat) (b : Raw.Budget) (seed : Seed)
    (parent child : Calls.Good) : Prop :=
  ∀ codes : Codes Raw.Full.Value, ∃ xs : List (Network.Answer Raw.Full.Value),
    Exits 1 2 parent.value parent child
      (run Raw.machine p b codes (initial Raw.machine p fid seed) xs) ∧
    Exits 1 2 parent.value parent child
      (run Raw.source p b codes (initial Raw.source p fid seed) xs)

/-- From a typed caller entry to a joined parent return on both
    scheduler cursors. The child consumes the same input stream.
    The parent continues at the advanced input and tick count. -/
theorem entered (began : Calls.Begins p fid args b f start store)
    (first : Raw.Full.Live Raw.machine Calls.engine p f b i
      start (Calls.boot f fid store b input) cfg s)
    (caller : Caller Raw.machine p b (solo seed cfg) f tr cfg mid last s m t h n k dst)
    (worker : Calls.enter p tr.fid tr.args (leftOver b last) fuel t.input = .success out)
    (endRun : Raw.Full.drive Raw.machine Calls.engine p f b j
      (awake p b last out.state.ticks) (Rejoin.write t dst out) = .success parent) :
    Rejoin.Installed p t tr dst out (Rejoin.write t dst out) ∧
    (Calls.engine.books (Rejoin.write t dst out)).Perm (Calls.engine.books s) ∧
    Both p fid b seed parent out := by
  have apart := Rejoin.separate (Spawn.checked caller.read) caller.early.live caller.late.live
  obtain ⟨ok,accounts,_⟩ := completed caller rfl rfl worker apart endRun ⟨unit,unit,unit⟩
  refine ⟨ok,accounts,?_⟩
  intro code
  obtain ⟨xs,_,initialRun⟩ := Typed.live Calls.lawful (plain _ _ _) first code seed unit
  obtain ⟨_,_,ys,_,result⟩ := completed caller rfl rfl worker apart endRun code
  let joinedRun := Replies ys 2 out ++ supply unit parent.value parent.choices
  let all := xs.map (encode unit) ++ joinedRun
  have finalRun : Exits 1 2 parent.value parent out
      (run Raw.machine p b code (initial Raw.machine p fid seed) all) := by
    rw [Typed.start seed began.2.2.1]
    unfold run at initialRun ⊢
    unfold all
    rw [List.foldl_append,initialRun]
    exact result
  refine ⟨all,finalRun,?_⟩
  have other := observed finalRun
  rw [Network.execution,Network.start] at other
  exact other

#print axioms observed
#print axioms entered
end Makoto.S1.Cooperative.Network.Typed.Fork
