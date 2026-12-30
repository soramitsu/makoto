import HostWorkerSharedPost

/-! The completed conditional block has no remaining instruction.
    Its removal consumes no tick in either branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

def dropAt (w : Start) (body : EchoStart.Body) (pc tick : Nat) :=
  EchoStart.cursor w.ctrl.saved tick [.block ⟨body.code,pc⟩]

theorem runMore {c d e : Config} {m u v : Mem} {n r : Nat}
    (first : run p g b n c m = some (d,u))
    (second : run p g b r d u = some (e,v)) : run p g b (n+r) c m = some (e,v) := by
  induction n generalizing c m with
  | zero =>
    simp only [run] at first
    split at first <;> try contradiction
    cases first
    simpa using second
  | succ n ih =>
    rw [Nat.succ_add,run]
    rw [run] at first
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at first ⊢
    obtain ⟨a,h,next⟩ := first
    refine ⟨a,h,?_⟩
    split at next <;> try contradiction
    split at next <;> try contradiction
    exact ih next

theorem clearBranch (wake : Bool)
    (shape : alignedService p g b (atChoice w body loc wake) (returned w t x y old) = true) :
    run p g b 1 (if wake then afterPost w body loc else atChoice w body loc false)
      (returned w t x y old) =
        some (dropAt w body 10 (23+wake.toNat),returned w t x y old) := by
  have ok : ∀ tail n, (aligned b (EchoStart.cursor w.ctrl.saved n tail) (returned w t x y old) &&
    eng.shape p g (returned w t x y old)) = true := fun _ _ => shape
  simp only [EchoStart.cursor] at ok
  cases wake <;>
    simp only [atChoice,afterPost,run,EchoStart.cursor,ok,spent,Raw.step,Raw.dispatch,
      Raw.machine,Raw.advance,Raw.fetch,Option.map_none,List.getElem?_nil,
      List.getElem?_cons_succ,Option.isSome_none,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true,EchoClose.taken,effectAt,
      guard,Option.bind_eq_bind,pure,Raw.moving,Raw.Config.set] <;> rfl

theorem dropPair (sites : EchoClose.Bundle p g loc body.code counter)
    (tick : Nat) (room : tick + 2 ≤ b.steps) :
    drops p b (dropAt w body 10 tick) = some (dropAt w body 12 (tick+2)) := by
  have at57 : body.code[10]? = _ := fetchedAt sites 6
  have at58 : body.code[11]? = _ := fetchedAt sites 7
  have at59 : body.code[12]? = _ := fetchedAt sites 8
  simp only [drops,dropAt,EchoStart.cursor,EchoStart.run,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,Raw.fetch,Option.map_some,Nat.reduceAdd,at57,at58,at59,
    EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Bool.and_false,ite_false,Bool.false_eq_true,Raw.plan,Raw.atom,Raw.act,
    Nat.not_lt_of_ge (by omega : tick+1 ≤ b.steps),
    Nat.not_lt_of_ge (by omega : tick+1+1 ≤ b.steps)]

#print axioms runMore
#print axioms clearBranch
#print axioms dropPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
