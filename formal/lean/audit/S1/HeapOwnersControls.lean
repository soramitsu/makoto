import HeapOwners

/-! Two initially adjacent two-byte allocations. Both contain a single
element and a spare byte. All grants below request four bytes. -/
namespace Makoto.S1.Heap.Reservation.Owners.Controls
open NativeProof

def layout (_ : Bool) : Layout := ⟨UInt8, encodeByte, [42], 1, 1⟩
def vec (base : Nat) : Vector := ⟨true,2,⟨3,⟨some base,1,[42,19]⟩⟩⟩
def start : State Bool := ⟨fun i => vec (if i then 0x1002 else 0x1000),0⟩

private theorem initial : Safe layout start := by
  constructor
  · intro i _
    refine ⟨rfl,by change (1 : ByteReserve.Word) ≤ 2; decide,
      by change (1 : ByteReserve.Word) ≠ 0; decide,⟨?_,rfl,rfl,rfl⟩⟩
    simp [start,State.view,vec,ByteReserve.Block.valid,ByteReserve.limit]
  · intro i; simp [start,vec]
  · intro i; cases i <;> simp [start,vec,Bounded,Placed]
  · intro i j ne a
    cases i <;> cases j <;> simp [start,vec,Span] at * <;> omega

def growAt (i : Bool) (p : Nat) : Event Bool := ⟨i,.reserve ⟨2,p⟩⟩
def yes : Oracle := fun _ => true

private theorem necessary {i : Bool} {p : Nat} (ok : Allowed layout yes start (growAt i p)) :
    Fresh start p 4 := by
  apply ok.grant 4
  · change WideReserve.nativePlan 1 2 2 1 = .request 4
    decide
  · rfl

/-- Even one byte of overlap with a different owner's *spare* capacity
is rejected. Its initialized prefix and base both differ. -/
theorem overlap : ¬ Allowed layout yes start (growAt false 0x1003) := by
  intro ok
  exact (necessary ok).2 true 0x1003 (by decide) (by decide)
    ⟨0x1002,rfl,by decide,by decide⟩

/-- While the old block is still live, even an otherwise isolated
replacement that begins at its old base is inadmissible. -/
theorem selfOverlap : ¬ Allowed layout yes start (growAt true 0x1002) := by
  intro ok
  exact (necessary ok).2 true 0x1002 (by decide) (by decide)
    ⟨0x1002,rfl,by decide,by decide⟩

theorem wrap : ¬ Allowed layout yes start (growAt false (2^64-3)) := by
  intro ok
  exact (by decide : ¬ ((2^64-3 : Nat)+4 ≤ 2^64)) (necessary ok).1.2

def oracle : Oracle := fun k => decide (0 < k)
def fit : Event Bool := ⟨false,.reserve ⟨1,0⟩⟩
def excess : Event Bool := ⟨true,.reserve ⟨0xffffffffffffffff,0⟩⟩
def first := growAt false 0x1004
def second := growAt true 0x1004
def stop : Event Bool := ⟨true,.release⟩
def refused : State Bool := ⟨start.atOwner,1⟩
def granted := advance layout oracle refused second
def freed := advance layout oracle granted stop
def finish := advance layout oracle freed first
def events := [fit,excess,first,second,stop,first]

private theorem one : advance layout oracle start fit = start :=
  noAttempt (i := false) (q := ⟨1,0⟩) rfl (.inl rfl)

private theorem two : advance layout oracle start excess = start :=
  noAttempt (i := true) (q := ⟨0xffffffffffffffff,0⟩) rfl (.inr rfl)

private theorem three : advance layout oracle start first = refused :=
  denied (i := false) (q := ⟨2,0x1004⟩) (k := 4) rfl rfl rfl

private theorem tailPath : Runs layout oracle freed [first] finish := by
  refine .cons ⟨rfl,?_⟩ (.nil _)
  intro k plan _
  change WideReserve.Plan.request 4 = .request k at plan
  cases plan
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro i a lo _
  change 0x1004 ≤ a at lo
  cases i
  · change ¬ Span (vec 0x1000).storage a
    simp [Span,vec]; omega
  · change ¬ Span (release (granted.atOwner true).storage) a
    simp [Span,release]

private theorem middlePath : Runs layout oracle refused [second,stop,first] finish := by
  refine .cons ⟨rfl,?_⟩ (.cons ⟨rfl,True.intro⟩ tailPath)
  intro k plan _
  change WideReserve.Plan.request 4 = .request k at plan
  cases plan
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro i a lo _
  change 0x1004 ≤ a at lo
  cases i <;> simp [Span,refused,start,vec] <;> omega

private theorem path : Runs layout oracle start events finish := by
  refine .cons ⟨rfl,?_⟩ ?_
  · intro _ _ yes
    contradiction
  rw [one]
  refine .cons ⟨rfl,?_⟩ ?_
  · intro _ _ yes
    contradiction
  rw [two]
  refine .cons ⟨rfl,?_⟩ ?_
  · intro _ _ yes
    contradiction
  rw [three]
  exact middlePath

/-- The first two calls draw nothing. The denial consumes draw 0,
the other owner's growth consumes draw 1, release consumes nothing and
retry consumes draw 2. The oracle is shared across both vectors. -/
theorem interleaved :
    Safe layout start ∧ Runs layout oracle start events finish ∧ Safe layout finish ∧
    advance layout oracle start fit = start ∧ advance layout oracle start excess = start ∧
    advance layout oracle start first = refused ∧ granted.cursor = 2 ∧ freed.cursor = 2 ∧
    finish.cursor = 3 ∧ (finish.atOwner false).storage.block.bytes = [42,19,0,0] :=
  ⟨initial,path,(historySafe initial path).safe,one,two,three,rfl,rfl,rfl,rfl⟩

/-- The exact same physical byte and numeric generation belong to
different owners on either side of release. Retaining the first token
does not confer access via the other owner. -/
theorem reuse :
    Access granted true 4 0 0x1004 ∧ Access finish false 4 0 0x1004 ∧
    (∀ g n a, ¬ Access finish true g n a) ∧ ¬ Access finish false 3 0 0x1000 := by
  have grantOK : Allowed layout oracle refused second := by
    cases middlePath with
    | cons ok _ => exact ok
  have refusedOK : Safe layout refused := by
    rw [← three]
    exact (stepSafe initial (o := oracle) (e := first)
      ⟨rfl,fun _ _ yes => by contradiction⟩).safe
  have grantedOK := (stepSafe refusedOK grantOK).safe
  have old := afterRelease (i := true) grantedOK rfl tailPath
  refine ⟨⟨0x1004,rfl,⟨rfl,by decide⟩,rfl⟩,⟨0x1004,rfl,⟨rfl,by decide⟩,rfl⟩,old.2,?_⟩
  rintro ⟨_,_,allowed,_⟩
  exact (by decide : (3 : Nat) ≠ 4) allowed.1

end Makoto.S1.Heap.Reservation.Owners.Controls
