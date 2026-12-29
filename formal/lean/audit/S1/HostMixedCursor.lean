import HostMixedReplay

/-! Changing the origin of an allocation stream preserves the actual
    allocation answers. Both box construction and vector reservation
    commute with restoring the original cursor on the returned store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}
def rebaseOracle (k : Nat) (o : Heap.Oracle) := fun i => o (k+i)
def memory (k : Nat) (s : HostBox.Memory obs) := {s with next := k+s.next}
def boxState (k : Nat) (r : BoxOracle.State) := {r with next := k+r.next}
def changed (k : Nat) (d : HostBox.Change obs) := {d with data := memory k d.data}

theorem drawAt (k : Nat) (o : Heap.Oracle) (n : Nat) (stock : List Nat)
    (v : Raw.Full.Value) (t : Store) :
    BoxOracle.draw o (k+n) stock v t =
      (BoxOracle.draw (rebaseOracle k o) n stock v t).map (fun (w,r) => (w,boxState k r)) := by
  cases stock <;> cases h : o (k+n) <;> simp [BoxOracle.draw,Heap.run,rebaseOracle,h,boxState,Nat.add_assoc]

theorem boxAt (k : Nat) (o : Heap.Oracle) (r : BoxOracle.State) (l : Nat) (x : Schema.Operand) :
    BoxOracle.install o (boxState k r) l x =
      (BoxOracle.install (rebaseOracle k o) r l x).map (boxState k) := by
  simp only [BoxOracle.install,boxState,Option.bind_eq_bind,drawAt]
  simp only [Option.bind_map,Option.map_bind,Option.pure_def,Function.comp_def,Option.map_some,boxState]

theorem allocationAt (k : Nat) (o : Heap.Oracle) (p : Schema.Program)
    (s : HostBox.Memory obs) (stmt : StmtKind) :
    HostBox.allocate o p (memory k s) stmt =
      (HostBox.allocate (rebaseOracle k o) p s stmt).map (boxState k) := by
  have eq : HostBox.box (memory k s) = boxState k (HostBox.box s) := rfl
  unfold HostBox.allocate
  rw [eq]
  simp only [memory,Option.bind_eq_bind,boxAt]
  simp only [Option.map_bind,Function.comp_def]
  rfl

theorem reservedAt (k : Nat) (o : Heap.Oracle) (s : HostBox.Memory obs)
    (site : HostReserve.Site) (id : Nat) (ids : List Nat) :
    HostReserve.apply o (memory k s) site id ids =
      memory k (HostReserve.apply (rebaseOracle k o) s site id ids) := by
  simp [HostReserve.apply,memory,rebaseOracle,HostBox.commit,Nat.add_assoc]


#print axioms drawAt
#print axioms boxAt
#print axioms allocationAt
#print axioms reservedAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
