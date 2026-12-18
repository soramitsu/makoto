import LocalCLookupEntry
import LocalCBucketExit

/-!
The slot, owner and two metadata words used after the while loop
come from the same selected bucket as the search. Only the insert
flag and storage for the three result locals are additional inputs.
-/
namespace NativeProof.LocalCLookup
open LocalCFrame (Memory Visible)
open LocalCMove (Writable)
open LocalCSearch (Outside)
open LocalCBucketEnd (Before Layout region dest Data)
open LocalCTest (word)

def Locals.result (x : Locals) (m : Memory) (insert j : Nat) : Data :=
  ⟨x.slot m, j, insert, (x.info m).len, (x.info m).cap⟩

structure Tail (v : Visible) (m : Memory) (x : Locals) (insert : Nat) : Prop where
  layout : Layout v (x.exit m)
  space : ∀ j, dest j →
    let r := region (x.exit m) j
    Writable m r.base r.size ∧ Free x r.base r.size ∧ Outside x.scan r.base r.size
  slotFree : Outside x.scan x.hash.slot 8
  flag : word v m x.insert 8 = some insert
  insertFree : Free x x.insert 8
  insertRange : Outside x.scan x.insert 8
  capFree : Outside x.scan (x.ptr m+16) 8
  bound : (x.info m).cap ≤ 8

variable {m u t : Memory} {v : Visible} {x : Locals} {insert j : Nat}

theorem Tail.before (post : Tail v m x insert) (env : Entry v m x) (done : Done v m u x) :
    Before v u x.scan (x.exit m) (x.slot m) insert (x.info m).cap := by
  have cap := done.frame _ _ env.table.capFree env.table.dstCap
  exact ⟨rfl, rfl, post.layout, fun l h =>
      (done.same (post.space l h).2.1).writable (post.space l h).1,
    fun l h => (post.space l h).2.2, done.slot,
    ((done.same post.insertFree).wordAt v).trans post.flag, (cap.wordAt v).trans env.table.cap,
    post.slotFree,post.insertRange,post.capFree⟩

theorem Tail.after (post : Tail v m x insert) (env : Entry v m x) (done : Done v m u x)
    (stop : LocalCSearch.State v u t x.scan j) :
    LocalCBucketEnd.State v t (x.exit m) (LocalCBucketEnd.start (x.exit m) (x.result m insert j)) :=
  (post.before env done).atExit (env.start done) stop

run_cmd do
  checkNativeProofAxioms ``Tail.before
  checkNativeProofAxioms ``Tail.after

end NativeProof.LocalCLookup
