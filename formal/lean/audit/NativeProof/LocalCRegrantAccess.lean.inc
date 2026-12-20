import LocalCRegrant
import LocalCCommitIDs

/-!
Recover exact retained events from a completed run. Each inversion
retains the old bytes, the installed bytes and the C result. An update
uses the previous value only in the postfix case.
-/
namespace NativeProof.LocalCRegrant
open LocalCFrame (Visible Memory Cell Byte Action Effect evaluate install plan accesses)
open LocalCEvaluation (Eval Policy Files Event)
open LocalCImages (Code)
open LocalCPrepare (Updated bump bumpOp increased)
open LocalCInput (Write put)
open LocalCHash (load perform encode wordLoad readEvent)
open LocalCLookupIO (seq)
open LocalCTest (word)

def getWord (a x : Nat) :=
  Event.access (.load a 8) ⟨encode x,[],.bytes (encode x)⟩

def increment (a x : Nat) (post : Bool) :=
  Event.access (bumpOp a post)
    ⟨encode x,(encode (x+1)).map Cell.byte,.bytes (encode (if post then x else x+1))⟩

def save (a : Nat) (bs : List Byte) :=
  Event.access (.store a bs) ⟨[],bs.map Cell.byte,.bytes bs⟩

variable {v : Visible} {p : Policy} {m t : Memory} {f g : Files}
  {es : List Event} {a x : Nat} {op : Action} {post : Bool}
  {r : Code} {bs : List Byte} {k : Nat → Code} {next : Effect → Code}

theorem accessOnly (run : Eval p (perform v op next) m f () t g es) :
    ∃ e tail, evaluate m op = some e ∧ es = .access op e :: tail ∧
      Eval p (next e) (install m op e) f () t g tail := by
  unfold perform at run
  split at run
  · cases run with
    | access ok rest => exact ⟨_,_,ok,rfl,rest⟩
  · cases run

theorem thenAccess (v : Visible) (op : Action) (next : Effect → Code) (r : Code) :
    seq (perform v op next) r = perform v op (fun e => seq (next e) r) := by
  unfold perform
  split <;> rfl

theorem readTail (got : word v m a 8 = some x)
    (run : Eval p (load v a 8 k) m f () t g es) :
    ∃ tail, es = getWord a x :: tail ∧ Eval p (k x) m f () t g tail := by
  obtain ⟨_,ok,same,value⟩ := wordLoad got
  obtain ⟨_,tail,also,rfl,rest⟩ := accessOnly run
  cases Option.some.inj (ok.symm.trans also)
  simp only [same,value] at rest
  refine ⟨tail,?_,rest⟩
  simp only [getWord,LocalCHash.readEffect,plan,LocalCCommit.original got]

theorem bumpTail (got : word v m a 8 = some x) (small : x+1 < 2^64)
    (run : Eval p (bump v a post k) m f () t g es) :
    ∃ u tail, es = increment a x post :: tail ∧ Updated v m u a (x+1) ∧
      Eval p (k (if post then x else x+1)) u f () t g tail := by
  obtain ⟨u,e,store,result⟩ := increased got small post
  obtain ⟨_,tail,also,rfl,rest⟩ := accessOnly run
  cases Option.some.inj (store.step.symm.trans also)
  simp only [store.memory,result] at rest
  refine ⟨u,tail,?_,⟨store.written,store.same⟩,rest⟩
  rw [(accesses store.step).2.1]
  cases post <;> simp only [increment,bumpOp,LocalCFrame.source,plan,
    LocalCCommit.original got,LocalCHash.decoded (n := x) (by omega),
    Bool.false_eq_true,if_false,if_true]

theorem saveTail (run : Eval p (seq (put v a bs) r) m f () t g es) :
    ∃ u tail, es = save a bs :: tail ∧ Write m u a bs ∧ Eval p r u f () t g tail := by
  rw [put,thenAccess] at run
  obtain ⟨e,tail,ok,rfl,rest⟩ := accessOnly run
  have effect : e = plan (.store a bs) [] := (accesses ok).2.1
  subst e
  exact ⟨_,tail,rfl,Write.created (act := .store a bs) rfl rfl,rest⟩

theorem saveLast (run : Eval p (put v a bs) m f () t g es) :
    es = [save a bs] ∧ g = f := by
  obtain ⟨e,_,ok,rfl,rest⟩ := accessOnly run
  have effect : e = plan (.store a bs) [] := (accesses ok).2.1
  subst e
  cases rest
  exact ⟨rfl,rfl⟩

run_cmd do
  checkNativeProofAxioms ``accessOnly
  checkNativeProofAxioms ``thenAccess
  checkNativeProofAxioms ``readTail
  checkNativeProofAxioms ``bumpTail
  checkNativeProofAxioms ``saveTail
  checkNativeProofAxioms ``saveLast

end NativeProof.LocalCRegrant
