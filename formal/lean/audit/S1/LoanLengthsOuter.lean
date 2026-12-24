import LoanLengthsUse

/-! The indices in the relay and dispatch claims refer to the data
visible at their own sites. Include the local prefix and matching
ordered slots, so an unrelated array of the same size is insufficient. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Use
open Sequence Sequence.Demo SourceValues Example Fixture
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def before (x y u v : Row) :=
  let t := setSlot (first x y u v) 2 (some (byte 9))
  setSlot t 0 (some (payload (left u v) (right v)))

def early := Op.index 3 0
def late (k : Nat) := Op.index 5 k
def load := Op.index 6 2

structure Relay (k : Nat) (x y u v : Row) : Prop where
  small : k < 6
  beginState : first x y u v 0 = some (payload (initial u v) (right v))
  ready : Regions.Core.run 7 (between.take 2) (first x y u v) = some (before x y u v)
  check1 : Transport.Checked types relaySig (before x y u v) rightPlace early
  written : Regions.Core.run 7 (between.drop 3) (early.stage (before x y u v)) =
    some (second x y u v)
  nextState : second x y u v 0 = some (payload (left u v) (changed y v))
  lastState : restored x y u v 0 = some (payload (final y u v) (changed y v))
  check2 : Transport.Checked types relaySig (restored x y u v) rightPlace (late k)
  check3 : Transport.Checked types relaySig ((late k).stage (restored x y u v)) leftPlace load

theorem relay {k : Nat} (claims : Claims.Obligations k) (x y u v : Row) : Relay k x y u v := by
  have bound := SourceValues.relay claims x y u v
  have fits : (k : Int) < 6 := bound.write
  refine ⟨Int.ofNat_lt.mp fits,rfl,rfl,?_,rfl,rfl,rfl,?_,?_⟩
  · exact Transport.single rfl bound.before rfl (by decide)
  · exact Transport.single rfl bound.write rfl (by
      change 0 ≤ (k : Int) ∧ (k : Int) ≤ 18446744073709551615
      omega)
  · exact Transport.single rfl bound.read rfl (by decide)

def firstPair := Op.index 1 1
def otherPair := Op.index 2 0
def outer : Place := ⟨0,[]⟩
def selected (x y u v : Row) := otherPair.stage (firstPair.stage (outerInput x y u v))

def transfer : Mixed.Plan :=
  ⟨7,none,[],[⟨0,⟨0,[.index 1]⟩,true,false⟩,⟨1,⟨0,[.index 2]⟩,false,false⟩],[]⟩

structure Dispatch (x y u v : Row) : Prop where
  first : Transport.Checked types (header (dispatcher 0)) (outerInput x y u v) outer firstPair
  next : Transport.Checked types (header (dispatcher 0))
    (firstPair.stage (outerInput x y u v)) outer otherPair
  apart : separate (selected x y u v) [.index 1] [.index 2] = true
  pairs : Loans.pairs (selected x y u v) transfer.loans = true
  passed : arguments transfer (selected x y u v) = middle x y u v

private theorem separated {s : Frame} (h : separate s [.index 1] [.index 2] = true) :
    Loans.pairs s transfer.loans = true := by
  simp [Loans.pairs,transfer,apart,h]

theorem dispatch {k : Nat} (claims : Claims.Obligations k) (x y u v : Row) :
    Dispatch x y u v := by
  have facts := SourceValues.dispatch claims x y u v
  have apart : separate (selected x y u v) [.index 1] [.index 2] = true :=
    Transport.distinct (a := 1) (b := 0) rfl rfl facts.separated
  refine ⟨Transport.single rfl facts.destination rfl (by decide),
    Transport.single rfl facts.source rfl (by decide),apart,separated apart,?_⟩
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

theorem requireAvailable {s : Frame} {f : Proc}
    (ready : f.parameters.all (fun i => (s i).isSome) = true)
    (positive : ∀ i ∈ f.positive, ∃ v rest, s i = some (.array (v::rest))) :
    available f s = true := by
  refine Bool.and_eq_true_iff.mpr ⟨ready,List.all_eq_true.mpr ?_⟩
  intro i hi
  obtain ⟨x,tail,seen⟩ := positive i hi
  rw [seen]

theorem fanCall {k : Nat} {x y : Row} (proof : Fan x y) :
    acceptsCall (atIndex k) 6 (header (caller 2 2)) (header (helper true)) plan (saved x y) = true := by
  have enough : available (helper true) (callArgs x y) = true :=
    requireAvailable rfl proof.positive
  simp only [acceptsCall,targets,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨rfl,?target⟩,rfl⟩,rfl⟩,rfl⟩,enough⟩
  case target => exact ⟨⟨⟨by exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,proof.pairs⟩,rfl⟩,rfl⟩

theorem dispatchCall {k : Nat} {x y u v : Row} (proof : Dispatch x y u v) :
    acceptsCall (atIndex k) 8 (header (dispatcher 0)) relaySig transfer (selected x y u v) = true := by
  simp only [acceptsCall,targets,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨rfl,?target⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  case target => exact ⟨⟨⟨by exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,proof.pairs⟩,rfl⟩,rfl⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths.Use
