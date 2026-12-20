import LocalCPrepareRead

/-!
The standard input check returns the payload image and readability
of the comparison buffer. Retain the exact image of that buffer too.
It must contain this lifetime's bytes even when an earlier owner used
the very same pointer and registry slot.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte Cell window)
open LocalCInput
open LocalCEvaluation (Policy)
open LocalCHash (Same encode encodeSize)
open LocalCPrepare (Run)

variable {v : Visible} {m : Memory} {b id dst ptr serial : Nat} {xs : List Byte}

theorem stageImage (p : Policy) (env : Start v m b id dst ptr serial xs) :
    ∃ t, Runs p (stage v b xs) m t (steps xs) ∧ Staged v m t b id dst ptr serial xs ∧
      window t ⟨b+24,xs.length⟩ = xs.map Cell.byte := by
  by_cases nil : xs = []
  · subst xs
    obtain ⟨t,ran,result⟩ := prepared p env
    exact ⟨t,ran,result,rfl⟩
  have raw := env.fresh nil
  have limit := env.limit
  have apart := raw.separate
  have ids := raw.idBlock
  have dsts := raw.dstBlock
  obtain ⟨s,loop,write⟩ := filled (bs := xs) p raw.original raw.scratch
  have left {a n : Nat} (ok : a+n ≤ b+24 ∨ b+24+xs.length ≤ a) : Same m s a n :=
    write.same ok
  have valid : LocalCMove.Valid v s ptr (b+24) xs.length false :=
    ⟨raw.original,raw.payload,write.live,(left (by omega)).writable raw.grant,
      fun _ => by omega,by omega,raw.nonnull,by have h := raw.endBlock;omega,raw.bound,by omega⟩
  obtain ⟨t,call,moved⟩ := copied p (((left (a := b) (n := 8) (by omega)).wordAt v).trans
    raw.pointer) valid write.image
  have keep {a n : Nat} (blk : a+n ≤ b+24 ∨ b+24+xs.length ≤ a)
      (buf : a+n ≤ ptr ∨ ptr+xs.length ≤ a) : Same m t a n :=
    fun j hj => (moved.same buf j hj).trans (left blk j hj)
  rw [stage,steps,if_neg nil,if_neg nil]
  exact ⟨t,loop.seq call,⟨moved.live,moved.bytes,(moved.same (by omega)).readable write.live,
    (keep (by omega) raw.idPtr).writable env.idSpace,
    (keep (by omega) raw.dstPtr).writable env.dest,
    fun _ => ((keep (by omega) (by omega)).wordAt v).trans raw.pointer,
    fun _ => ((keep (by omega) (by omega)).wordAt v).trans raw.identity,
    fun j orig buf => (moved.frame j buf).trans (write.frame j orig)⟩,
    write.preserved (moved.same (by omega))⟩

theorem fillImage (p : Policy) (env : Start v m b id dst ptr serial xs) :
    ∃ u, Run v p (program v b id dst xs) m u ∧ Done v m u b id dst ptr serial xs ∧
      window u ⟨b+24,xs.length⟩ = xs.map Cell.byte := by
  obtain ⟨t,run,ready,original⟩ := stageImage p env
  obtain ⟨q,identity,idWrite⟩ := store (bs := encode (tag serial xs)) (a := id) (m := t)
    (v := v) p (by rw [encodeSize];exact env.ids) (by rw [encodeSize];exact ready.idSpace)
  have same : Same t q dst 24 := idWrite.same (by rw [encodeSize];exact env.separation.symm)
  obtain ⟨u,result,hdr⟩ := store (bs := descriptor ptr xs.length) (a := dst) (m := q)
    (v := v) p (by rw [width];exact env.header) (by rw [width];exact same.writable ready.dest)
  obtain ⟨es,exec,_⟩ := run.seq (saved env ready identity idWrite result)
  refine ⟨u,⟨inserts ..,es,exec⟩,finish env ready idWrite hdr,?_⟩
  by_cases nil : xs = []
  · subst xs; rfl
  have limit := env.limit
  have ids := (env.fresh nil).idBlock
  have dsts := (env.fresh nil).dstBlock
  have first : Same t q (b+24) xs.length := idWrite.same (by rw [encodeSize];omega)
  have last : Same q u (b+24) xs.length := hdr.same (by rw [width];omega)
  exact last.image.trans (first.image.trans original)

run_cmd do
  checkNativeProofAxioms ``stageImage
  checkNativeProofAxioms ``fillImage

end NativeProof.LocalCReuse
