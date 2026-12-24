import LoanNestedClaims
import LoanLengthsClaims
import LoanControlNested

/-! Apply the actual nested scalar claims. The arguments for a loop
header include its arbitrary array, the entry array and every writeback
seen by that path. No call requires an arbitrary placeholder list. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
open Fixture (Row)
open Sequence.Certificates.NestedReceipt
open Lengths.SourceValues
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure Input where
  a : Row
  b : Row
  c : Row
  d : Row

def Input.array (p : Input) := [pair p.a p.b,pair p.c p.d]
def Input.write (p : Input) : Input :=
  ⟨p.a,p.b,Dispatch.postLeft p.b p.c,Dispatch.postRight p.b p.d⟩

theorem Input.typed (p : Input) : Makoto.Seq.len p.array = 2 ∧
    ∀ i : Int, 0 ≤ i → i < 2 → ValidPair (Makoto.Seq.get p.array i) := by
  refine ⟨rfl,?_⟩
  intro i lo hi
  have mem := Lengths.SourceValues.member (xs := p.array) lo hi
  simp only [array,List.mem_cons,List.not_mem_nil,or_false] at mem
  unfold array
  rcases mem with e|e <;> rw [e] <;> exact pairOK _ _

def Word (x : Int) := 0 ≤ x ∧ x ≤ 65535

structure Header (n k i : Int) : Prop where
  input : Octet n
  left : Octet k
  total : Word i
  inv : i + k = n

theorem entry (g : goal17) (p : Input) {n : Int} (hn : Octet n) : Header n n 0 :=
  ⟨hn,hn,by unfold Word; decide,g n p.array p.write.array p.write.array n 0
    hn p.typed p.write.typed rfl rfl rfl hn rfl (by decide)⟩

variable {n k i : Int}

theorem guard_true (g : goal20) (p r : Input) (h : Header n k i) (b : decide (k > 0) = true) :
    k > 0 :=
  g n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl b

theorem returns (g : goal25) (p r : Input) (h : Header n k i) (b : decide (k > 0) = false) :
    i = n :=
  g n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0)) r.write.array
    r.write.array h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl b r.write.typed rfl rfl

theorem helper (g : goal26) (post : goal27) (r : Input) (hk : Octet k) (pre : k > 0) :
    ∃ z : Int, Octet z ∧ z = k-1 := by
  have safe := g k r.array r.write.array r.write.array hk r.typed pre r.write.typed rfl rfl
  exact ⟨k-1,safe,post k r.array r.write.array r.write.array (k-1) hk r.typed pre
    r.write.typed rfl rfl rfl safe⟩

structure After (n k i : Int) : Prop extends Header n k i where
  guard : decide (k > 0) = true
  output : Octet (k-1)
  add : Word (i+1)
  inner : i+1 + (k-1) = n

theorem body (g : goal21) (init : goal22) (p r : Input) (h : Header n k i)
    (b : decide (k > 0) = true) {z : Int} (hz : Octet z) (summary : z = k-1) : After n k i := by
  have safe := g n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    z r.write.array r.write.array z z
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl b hz r.write.typed rfl summary rfl rfl rfl hz
  have established := init n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    z r.write.array r.write.array z z (i+1) (i+1)
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl b hz r.write.typed rfl summary rfl rfl rfl hz rfl safe rfl safe
  subst z
  exact ⟨h,b,hz,safe,established⟩

#print axioms entry
#print axioms guard_true
#print axioms returns
#print axioms helper
#print axioms body
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
