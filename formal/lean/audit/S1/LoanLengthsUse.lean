import LoanLengthsTransport

/-! The released obligations are sufficient for the two bounds tests
in put, all three tests in fan, its dynamic separation check and both
positive slice preconditions. The actual caller passes two-element
slices. The helper lemma works with arbitrary nonempty machine-sized
lists, including inputs that cannot come from this caller. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Use
open Sequence Sequence.Demo SourceValues Example Fixture
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

def data (a d : List UInt8) (b c : UInt8) := helperArgs (a.map byte) (d.map byte) b c
def zeroA := Op.index 4 0
def zeroD := Op.index 5 0

theorem bytes {s : Frame} {i : Nat} {xs : List UInt8}
    (seen : s i = some (.array (xs.map byte))) :
    extent s ⟨i,[]⟩ = some (seq xs).length := by
  have typed : Typed types (.Slice u8) (.array (xs.map byte)) := by
    apply Typed.slice
    intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact .int (fitsByte a)
  have live := readable typed
  simp [extent,readView,view,seen,descend,live,Value.elems,seq]

structure Put (s : Frame) : Prop where
  left : Transport.Checked types (header (helper true)) s ⟨0,[]⟩ zeroA
  right : Transport.Checked types (header (helper true)) (zeroA.stage s) ⟨3,[]⟩ zeroD
  ran : Regions.Core.run 5 ((helper true).setup.take 2) s =
    some (zeroD.stage (zeroA.stage s))

theorem put {k : Nat} (claims : Claims.Obligations k) {a d : List UInt8} (b c : UInt8)
    (la : Small a) (ld : Small d) (pa : a ≠ []) (pd : d ≠ []) :
    Put (data a d b c) := by
  obtain ⟨checkA,checkD⟩ := SourceValues.put claims b c la ld pa pd
  have first : Transport.Checked types (header (helper true)) (data a d b c) ⟨0,[]⟩ zeroA :=
    Transport.single (bytes (xs := a) rfl) checkA rfl (by decide)
  have second : Transport.Checked types (header (helper true)) (zeroA.stage (data a d b c))
      ⟨3,[]⟩ zeroD := Transport.single (bytes (xs := d) rfl) checkD rfl (by decide)
  refine ⟨first,second,?_⟩
  change Regions.Core.run 5 [(0,zeroA.cmd ⟨0,[]⟩),(1,zeroD.cmd ⟨3,[]⟩)] _ = _
  rw [Regions.Core.run,first.runs]
  change Regions.Core.run 5 [(1,zeroD.cmd ⟨3,[]⟩)] _ = _
  rw [Regions.Core.run,second.runs]
  rfl

def leftPlace : Place := ⟨0,[.field 0,.field 0]⟩
def rightPlace : Place := ⟨0,[.field 1,.field 0]⟩
def leftView := Op.window 1 2 0 2
def leftByte := Op.index 3 2
def rightView := Op.window 4 5 0 2
def saved (x y : Row) := rightView.stage (leftByte.stage (leftView.stage (input x y)))
def callArgs (x y : Row) := arguments plan (saved x y)

theorem args (x y : Row) : callArgs x y = data [x.a,x.b] [y.a,y.b] x.c y.flag := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

structure Fan (x y : Row) : Prop where
  first : Transport.Checked types (header (caller 2 2)) (input x y) leftPlace leftView
  next : Transport.Checked types (header (caller 2 2))
    (leftView.stage (input x y)) leftPlace leftByte
  last : Transport.Checked types (header (caller 2 2))
    (leftByte.stage (leftView.stage (input x y))) rightPlace rightView
  beforeCall : Regions.Core.run 6 (caller 2 2).setup (input x y) = some (saved x y)
  separated : separate (saved x y) [.range 1 2] [.index 3] = true
  pairs : Loans.pairs (saved x y) plan.loans = true
  positive : ∀ i ∈ (helper true).positive, ∃ value rest, callArgs x y i = some (.array (value::rest))
  entry : Starts good.toWorld (header (helper true)) (callArgs x y)
  child : Put (callArgs x y)

private theorem pairsFrom {s : Frame}
    (disjoint : separate s [.range 1 2] [.index 3] = true) : Loans.pairs s plan.loans = true := by
  simp [Loans.pairs,plan,apart,separate] at *
  exact disjoint

theorem fan {k : Nat} (claims : Claims.Obligations k) (x y : Row) : Fan x y := by
  have facts := SourceValues.fan claims x y
  have first : Transport.Checked types (header (caller 2 2)) (input x y) leftPlace leftView :=
    Transport.range rfl facts.order1 facts.high1 rfl rfl (by decide) (by decide) (by decide)
  have next : Transport.Checked types (header (caller 2 2))
      (leftView.stage (input x y)) leftPlace leftByte :=
    Transport.single rfl facts.single rfl (by decide)
  have last : Transport.Checked types (header (caller 2 2))
      (leftByte.stage (leftView.stage (input x y))) rightPlace rightView :=
    Transport.range rfl facts.order2 facts.high2 rfl rfl (by decide) (by decide) (by decide)
  have disjoint : separate (saved x y) [.range 1 2] [.index 3] = true :=
    Transport.outside (a := 0) (b := 2) (k := 2) rfl rfl rfl facts.disjoint
  have left := Transport.positive (s := callArgs x y) (i := 0) (ys := [byte x.a,byte x.b])
    rfl rfl facts.positive1
  have right := Transport.positive (s := callArgs x y) (i := 3) (ys := [byte y.a,byte y.b])
    rfl rfl facts.positive2
  have positive : ∀ i ∈ (helper true).positive,
      ∃ value rest, callArgs x y i = some (.array (value::rest)) := by
    intro i hi
    change i ∈ [0,3] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact left
    · exact right
  have typed := (start true 2 2 x y).valid
  have now := (last.preserve (next.preserve (first.preserve typed).1).1).1
  have checked : acceptsCall good 6 (header (caller 2 2)) (header (helper true))
      plan (saved x y) = true := by rfl
  obtain ⟨_,_,_,_,init⟩ := Sequence.prepared now checked
  have entry : Starts good.toWorld (header (helper true)) (callArgs x y) :=
    { init with positive := positive }
  refine ⟨first,next,last,rfl,disjoint,pairsFrom disjoint,positive,entry,?_⟩
  rw [args]
  exact put claims _ _ (by unfold Small; simp) (by unfold Small; simp) (by simp) (by simp)

end Makoto.S1.Loans.Nested.Borrow.Lengths.Use
