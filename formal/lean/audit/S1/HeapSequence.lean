import HeapLifetime
import HeapCalls

/-! Apply the transition to the vector declaration actually decoded in
the production Core fixture. The lifetime theorem permits arbitrary
failure sequences and numeric addresses. The concrete fixture uses u8. -/
namespace Makoto.S1.Heap.Reservation
open NativeProof.ByteReserve (Word)
open Contracts Schema Windows

def encodeByte (x : UInt8) := [x]

theorem linkedHistory (p : Schema.Program)
    (seen : CoreBytes.Projected Fixture.raw Schema.decode p)
    {x : Live} {xs : List UInt8} {len : Word} (valid : Valid encodeByte xs len 1 x)
    (o : Oracle) :
    ∃ g f, direct p 6 = some (g,f) ∧ record (.Int .U8) "u8" .VecTryReserve = some f ∧
    ∀ (qs : List Request) (q : Request),
      let y := sequence len 1 o x qs
      Valid encodeByte xs len 1 y ∧
      Requires g (request xs y.cap q.count 1) ∧ Conforms f xs len 1 o y q ∧
      (Changed y.storage (perform len 1 o y q).storage →
        ∀ rest j, ¬ permits (sequence len 1 o y (q::rest)).storage y.storage.generation j) ∧
      ∀ j k, ¬ permits (release y.storage) j k := by
  -- Pick the direct caller once. All future transitions use the same
  -- record. The input-dependent part of the contract is re-evaluated.
  have eq := Fixture.reserveSite seen
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp
    (show (record (.Int .U8) "u8" .VecTryReserve).isSome = true from rfl)
  unfold observed expected at eq
  rw [h,Option.map_some] at eq
  obtain ⟨⟨g,callee⟩,directly,same⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,clausesEq⟩ := Site.mk.inj same
  refine ⟨g,_,directly,h,?_⟩
  intro qs q
  have ok := (history valid o qs).1
  refine ⟨ok,?_,conforms h ok q o,fun grew rest j => permanent ok o q grew rest j,dead _⟩
  let op := request xs (sequence len 1 o x qs).cap q.count 1
  have pre := (requires_iff (op := op) h).mpr (formed ok.length ok.ordered)
  exact ⟨pre.1,(congrFun (congrFun clausesEq UInt8) (entry op)).mpr pre.2⟩

namespace Controls

def storage : Storage := ⟨3,⟨some 0x1000,1,[42,19]⟩⟩
def state : Live := ⟨2,storage,0⟩
def again : Request := ⟨2,0x1000⟩

theorem eligible : Valid encodeByte [42] 1 1 state := by
  refine ⟨rfl,by decide,by decide,⟨?_,rfl,rfl,rfl⟩⟩
  simp [state,storage,NativeProof.ByteReserve.Block.valid,NativeProof.ByteReserve.limit]

theorem sameAddress :
    let c := perform 1 1 (fun _ => true) state again
    c.storage.block.ptr = storage.block.ptr ∧ c.storage.block.bytes = [42,19,0,0] ∧
    permits c.storage 4 0 ∧ ¬ permits c.storage 3 0 := by
  refine ⟨rfl,rfl,⟨rfl,by decide⟩,?_⟩
  exact stale storage 4 0x1000 0

theorem retry :
    let o := fun i => decide (i = 1)
    let refused := perform 1 1 o state again
    let granted := perform 1 1 o refused again
    refused.storage = storage ∧ refused.cursor = 1 ∧ granted.cursor = 2 ∧
    granted.cap = 4 ∧ granted.storage.generation = 4 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem noAttempt :
    let o := fun _ => true
    perform 1 1 o state ⟨1,0x4000⟩ = state ∧
    perform 1 1 o state ⟨0xffffffffffffffff,0x4000⟩ = state := ⟨rfl,rfl⟩

theorem zeroRoom :
    ¬ permits ⟨4,⟨some 0x1000,0,[]⟩⟩ 4 0 := fun h => Nat.not_lt_zero 0 h.2

end Controls
end Makoto.S1.Heap.Reservation
