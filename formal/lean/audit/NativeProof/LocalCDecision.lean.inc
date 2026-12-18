import LocalCAggregate
import LocalCCandidateFields
import LocalCTestLookup

/-!
Read the decision from the source descriptor and the original bytes.
Only the new k local needs a fresh writable region here. Payloads may
overlap each other. Sampling the candidate requires its entire payload,
even when no comparison occurs. The query bytes are needed only on
the equal, positive length path.
-/
namespace NativeProof.LocalCDecision
open LocalCFrame (Visible Memory window value)
open LocalCMove (Public Writable)
open LocalCTest
open LocalCAggregate
open LocalCCandidate (Header Payload metadata)

def data (m : Memory) (addr : Nat) :=
  (window m ⟨(metadata m addr).ptr,(metadata m addr).len⟩).map value

def Compared (m : Memory) (src q : Nat) :=
  (metadata m src).len = (metadata m q).len ∧ (metadata m src).len ≠ 0

structure Input (v : Visible) (m : Memory) (i index src dst q : Nat) : Prop where
  idx : word v m i 8 = some index
  bound : index < 8
  head : Header m src
  pay : Payload m src
  query : Header m q
  source : Public v src 24
  dest : Public v dst 24
  other : Public v q 24
  space : Writable m dst 24
  aligned : dst % 8 = 0
  address : dst ≠ 0 ∧ dst+24 < 2^64
  separateIndex : Separate dst i 8
  separateQuery : Separate dst q 24
  separateSource : Separate dst src 24
  otherIndex : Separate q i 8
  outside : Separate dst (metadata m src).ptr (metadata m src).len
  exposed : Public v (metadata m src).ptr (metadata m src).len
  right : Compared m src q → Payload m q ∧ Public v (metadata m q).ptr (metadata m q).len ∧
    Separate dst (metadata m q).ptr (metadata m q).len

variable {v : Visible} {m : Memory} {i index src dst q : Nat}

theorem distinct (env : Input v m i index src dst q) : [i,dst,q,dst+8,q+8].Nodup := by
  have hi := env.separateIndex
  have hq := env.separateQuery
  have ho := env.otherIndex
  unfold Separate at hi hq ho
  simp
  omega

theorem fields (env : Input v m i index src dst q) :
    let u := saved m src dst
    word v u i 8 = some index ∧
    word v u dst 8 = some (metadata m src).ptr ∧
    word v u (dst+8) 8 = some (metadata m src).len ∧
    word v u q 8 = some (metadata m q).ptr ∧
    word v u (q+8) 8 = some (metadata m q).len := by
  have sep := env.separateQuery
  unfold Separate at sep
  refine ⟨(preservedWord env.separateIndex _ _ _).trans env.idx,
    wordAt env.dest env.head.live (off := 0) (by decide),
    wordAt env.dest env.head.live (off := 8) (by decide), ?_, ?_⟩
  · rw [preservedWord (by unfold Separate; omega)]
    exact publicWord (slicePublic env.other (off := 0) (by decide))
      (sliceLive env.query.live (off := 0) (by decide))
  · rw [preservedWord (by unfold Separate; omega)]
    exact publicWord (slicePublic env.other (by decide)) (sliceLive env.query.live (by decide))

theorem payloads (env : Input v m i index src dst q) (reach : Compared m src q) :
    let u := saved m src dst
    (metadata m src).ptr ≠ 0 ∧ (metadata m q).ptr ≠ 0 ∧
    bytes v u (metadata m src).ptr (metadata m src).len = some (data m src) ∧
    bytes v u (metadata m q).ptr (metadata m src).len = some (data m q) := by
  obtain ⟨payload, pub, sep⟩ := env.right reach
  refine ⟨env.head.checked.2.2.resolve_left reach.2,
    env.query.checked.2.2.resolve_left (reach.1 ▸ reach.2), ?_, ?_⟩
  · rw [preservedBytes env.outside]
    exact publicBytes env.exposed env.pay.live
  · rw [reach.1, preservedBytes sep]
    exact publicBytes pub payload.live

theorem valid (env : Input v m i index src dst q) : Valid v (saved m src dst) i dst q := by
  obtain ⟨idx, pl, xl, pr, xr⟩ := fields env
  refine ⟨_, _, _, idx, xl, xr, env.bound, env.head.checked.1, env.query.checked.1, ?_⟩
  intro eq nonempty
  obtain ⟨nl,nr,ls,rs⟩ := payloads env ⟨eq,nonempty⟩
  exact ⟨_,_,_,_,pl,pr,nl,nr,ls,rs⟩

theorem decision (env : Input v m i index src dst q) :
    result v (saved m src dst) (lookup i dst q) = some (data m src == data m q) := by
  obtain ⟨idx, pl, xl, pr, xr⟩ := fields env
  have hi := env.bound
  have hx := env.head.checked.1
  have hy := env.query.checked.1
  by_cases eq : (metadata m src).len = (metadata m q).len
  · by_cases empty : (metadata m src).len = 0
    · have zero := eq.symm.trans empty
      simp [result, lookup, operand, idx, xl, xr, predicateOK, hi, empty, zero, data, window]
    · obtain ⟨nl,nr,ls,rs⟩ := payloads env ⟨eq,empty⟩
      simp [result, lookup, operand, idx, xl, xr, predicateOK, hi, hx, empty,
        cmpValue, compareOK, pl, pr, nl, nr, Nat.not_lt.mpr hx, ls, rs, ← eq]
      rfl
  · have ne : data m src ≠ data m q := by
      intro same
      apply eq
      simpa [data, window] using congrArg List.length same
    simp [result, lookup, operand, idx, xl, xr, predicateOK, hi, hx, hy, eq, ne]

run_cmd do
  checkNativeProofAxioms ``distinct
  checkNativeProofAxioms ``fields
  checkNativeProofAxioms ``payloads
  checkNativeProofAxioms ``valid
  checkNativeProofAxioms ``decision

end NativeProof.LocalCDecision
