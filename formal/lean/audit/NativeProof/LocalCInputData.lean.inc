import LocalCInputWrite

/-!
The source loop consumes successfully converted, byte-bounded scanf
results. Only the index, bound, scanf temporaries and local pointer b
are projected to values. Each input byte updates b->original before
memcpy. The pointer argument of memcpy is loaded from the block.
-/
namespace NativeProof.LocalCInput
open LocalCFrame (Memory Visible Cell Byte window inside permit install)
open LocalCEvaluation (Policy Eval Inserts)
open LocalCImages (Code)
open LocalCMove (Readable Writable Public)
open LocalCHash (load perform)
open LocalCLookupIO (seq publicLoad)
open LocalCTest (word)

def fill (v : Visible) : Nat → List Byte → Code
  | _, [] => .done ()
  | a, b :: bs => seq (put v a [b]) (fill v (a+1) bs)

def copy (v : Visible) (block n : Nat) : Code :=
  load v block 8 fun ptr =>
  perform v (.move ptr (block+24) n false) fun _ => .done ()

variable {v : Visible} {m t u : Memory} {ptr block a n : Nat} {bs : List Byte}
  {p : Policy} {b : Byte}

theorem fillInserts (v : Visible) (a : Nat) (bs : List Byte) :
    Inserts v (fill v a bs) (fill v a bs) := by
  induction bs generalizing a with
  | nil => exact .done
  | cons b bs ih => exact seqInserts (putInserts ..) (ih _)

theorem copyInserts (v : Visible) (block n : Nat) :
    Inserts v (copy v block n) (copy v block n) :=
  LocalCHash.loadInserts fun _ => LocalCHash.performInserts fun _ => .done

theorem Write.cons (first : Write m t a [b]) (rest : Write t u (a+1) bs) :
    Write m u a (b::bs) := by
  constructor
  · have atHead : u a = .byte b := by
      rw [rest.frame a (by simp only [inside]; omega)]
      simpa [window] using first.image
    have pref : window u ⟨a,bs.length+1⟩ = u a :: window u ⟨a+1,bs.length⟩ := by
      simp only [window,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      rw [show a+j.succ = a+1+j by omega]
    rw [List.length_cons,pref,atHead,rest.image,List.map_cons]
  · intro j hj
    simp only [inside,List.length_cons] at hj
    exact (rest.frame _ (by simp only [inside]; omega)).trans
      (first.frame _ (by simp only [inside,List.length_cons,List.length_nil]; omega))

theorem filled (p : Policy) (pub : Public v a bs.length) (live : Writable m a bs.length) :
    ∃ u, Runs p (fill v a bs) m u bs.length ∧ Write m u a bs := by
  induction bs generalizing a m with
  | nil => exact ⟨m,Runs.done p m,⟨rfl,fun _ _ => rfl⟩⟩
  | cons b bs ih =>
    have firstPub : Public v a 1 := fun i hi => pub i (by simp; omega)
    have firstLive : Writable m a 1 := fun i hi => live i (by simp; omega)
    obtain ⟨t,start,first⟩ := store (bs := [b]) p firstPub firstLive
    have tailPub : Public v (a+1) bs.length := by
      intro i hi
      rw [Nat.add_assoc]
      exact pub _ (by simp; omega)
    have tailLive : Writable m (a+1) bs.length := by
      intro i hi
      rw [Nat.add_assoc]
      exact live _ (by simp; omega)
    have same := first.same (n := bs.length) (b := a+1) (Or.inr (Nat.le_refl _))
    obtain ⟨u,finish,rest⟩ := ih tailPub (same.writable tailLive)
    refine ⟨u,?_,first.cons rest⟩
    rw [fill,List.length_cons,Nat.add_comm bs.length]
    exact start.seq finish

theorem copied (p : Policy) (read : word v m block 8 = some ptr)
    (valid : LocalCMove.Valid v m ptr (block+24) bs.length false)
    (image : window m ⟨block+24,bs.length⟩ = bs.map Cell.byte) :
    ∃ u, Runs p (copy v block bs.length) m u 2 ∧ Write m u ptr bs := by
  let op := LocalCFrame.Action.move ptr (block+24) bs.length false
  let e := LocalCMove.effect m ptr (block+24) bs.length false
  have allow : permit v .program op = true := Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp (publicLoad valid.source)).1,
      (Bool.and_eq_true_iff.mp (publicLoad valid.target)).1⟩
  have effect : e.writes = bs.map Cell.byte := image
  refine ⟨install m op e,?_,Write.created rfl effect⟩
  unfold copy
  apply Runs.load read
  change Runs p (perform v op _) m (install m op e) 1
  rw [perform,if_pos allow]
  exact ⟨[_],fun _ => .access (LocalCMove.primitive valid) .done,rfl⟩

run_cmd do
  checkNativeProofAxioms ``fillInserts
  checkNativeProofAxioms ``copyInserts
  checkNativeProofAxioms ``Write.cons
  checkNativeProofAxioms ``filled
  checkNativeProofAxioms ``copied

end NativeProof.LocalCInput
