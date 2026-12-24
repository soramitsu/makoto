import LoanMachineNonempty

/-! The physical loop copies the return byte from slot 5 to slot 2.
Slot 5 can therefore still hold a byte at the next call. The separation
adapter used by the normalized projection requires a vacant destination.
Prove that masking this one slot agrees with staging the call on the
unchanged frame and overwriting slot 5 only after restoration. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 8000000

def retained (s : Frame) (j : Int) (a : Value) :=
  setSlot (bindArray s a) 2 (some (.num .u8 j))

def copyResult (s : Frame) := setSlot s 2 (s 5)

theorem copied (s : Frame) :
    copyResult s 2 = s 5 ∧ copyResult s 5 = s 5 ∧ copyResult s 1 = s 1 := ⟨rfl,rfl,rfl⟩

/-- Only the vacancy test for the known scalar destination is omitted
during staging. The base is not cleared. Writeback uses the unmodified
decoded plan, including the actual destination. -/
def overwrite (p : Schema.Program) (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let g ← graph p
  let (plan,_,beforeSub) ← sites p
  let (base,entry) ← Mixed.prepare s {plan with dst := none}
  let restored ← unitCall g order beforeSub entry
  let z ← decrement restored
  Mixed.finish plan base restored z

variable {p : Schema.Program} {j : Int} {order : Sequence.Orders}

theorem untouched (s : Frame) (j : Int) (x y u v : Row) :
    let live := retained s j (rows x y u v)
    live 5 = s 5 ∧ actual s j (rows x y u v) = setSlot live 5 none ∧
      Mixed.prepare live {loopCall with dst := none} =
        some (live,argument j (rows x y u v)) ∧
      Mixed.prepare (setSlot live 5 none) loopCall =
        some (setSlot live 5 none,argument j (rows x y u v)) :=
  ⟨rfl,rfl,rfl,staged s j x y u v⟩

theorem ignore_old (s : Frame) (a : Option Value) (z : Value) :
    setSlot (setSlot (setSlot s 5 none) 1 a) 5 (some z) = setSlot (setSlot s 1 a) 5 (some z) := by
  funext i
  by_cases eq : i = 5
  · subst i; rfl
  simp [setSlot,eq]

theorem overwrites (link : Corresponds p prog) (dom : 0 < j ∧ j ≤ 255)
    (s : Frame) (x y u v : Row) (ok : Sequence.Allowed order) :
    overwrite p order (retained s j (rows x y u v)) =
      some (setSlot (bindArray (retained s j (rows x y u v)) (written x y u v))
        5 (some (.num .u8 (j-1)))) := by
  have fits : (CoreVC.Scalar.num .U8).fits j := by
    change 0 ≤ j ∧ j ≤ 255
    omega
  let src := retained s j (rows x y u v)
  let entry := argument j (rows x y u v)
  let restored := bindArray entry (written x y u v)
  have stagedLive : Mixed.prepare src {loopCall with dst := none} = some (src,entry) :=
    (untouched s j x y u v).2.2.1
  have ran : unitCall (Sequence.Demo.series 1) order dispatch entry = some restored :=
    fired (setSlot (fun _ => none) 0 (some (.num .u8 j))) _ _ _ _ ok
  have sub : decrement restored = some (.num .u8 (j-1)) := by
    have seen : restored 0 = some (.num .u8 j) := rfl
    simp [decrement,seen,Value.num,guard,fits,dom.1]
  change overwrite p order src = _
  simp only [overwrite,link.loans,link.calls,stagedLive,ran,sub,bind,Option.bind_some]
  rfl

theorem noninterference (link : Corresponds p prog) (dom : 0 < j ∧ j ≤ 255)
    (s : Frame) (x y u v : Row) (ok : Sequence.Allowed order) :
    overwrite p order (retained s j (rows x y u v)) =
      runStep p order (actual s j (rows x y u v)) := by
  rw [overwrites link dom s x y u v ok, uses_step link, executed _ _ _ _ _ dom ok]
  exact congrArg some (ignore_old _ _ _).symm

variable {n : Int} {x y u v : Row} {t : Bridge.State} {steps : Nat} {w : Frame}

theorem every_overwrite (exec : Execution p n x y u v t steps w)
    {m : Nat} {c b : Config} {e : Entry.Event} {o : Choice}
    (path : Prefix prog (atIndex 1) Dispatch.route (start n x y u v) m c)
    (perm : Allowed o) (st : step prog (atIndex 1) Dispatch.route o c = some (.pop e,b)) :
    ∃ k a, e.args = [k] ∧ e.value = k-1 ∧ c.memory.current.frame 0 = some a ∧
      ∀ s order, Sequence.Allowed order →
        let saved := retained s k a
        saved 5 = s 5 ∧ overwrite p order saved =
          some (setSlot (setSlot saved 1 (b.memory.current.frame 0)) 5 (some (.num .u8 e.value))) := by
  obtain ⟨_,k,a,args,fit,answer,seen,site⟩ := exec.everyCall _ _ _ _ _ path perm st
  obtain ⟨i,j,left,right,shape⟩ := canonical (Total.progress exec.result.total _ _ path).2.1
  rw [shape] at seen
  change some (rows i j left right) = some a at seen
  cases seen
  refine ⟨k,rows i j left right,args,answer,by rw [shape]; rfl,?_⟩
  intro s order allowed
  refine ⟨rfl,?_⟩
  exact (noninterference exec.link fit s i j left right allowed).trans
    ((site s order allowed).trans (congrArg some (ignore_old _ _ _)))

#print axioms copied
#print axioms untouched
#print axioms noninterference
#print axioms every_overwrite
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
