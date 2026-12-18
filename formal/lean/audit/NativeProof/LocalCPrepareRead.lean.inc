import LocalCPrepareFresh
import LocalCInput
import LocalCRecordInput

/-!
The supplied octets stand for successful calls of number after the
range checks. The caller supplies no allocated block, descriptor,
input image, identity, live count after the call or event trace.
The successful allocation schedule uses the next disjoint grant.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCMove (Public Writable Readable)
open LocalCHash (load)
open LocalCTest (word)
open LocalCCandidate (metadata)
open LocalCDecision (data)
open LocalCLookupIO (seq)
open LocalCRecord (Descriptor)

def used (i : Nat) (bs : List Byte) := if bs = [] then i else i+1
def address (i : Nat) (bs : List Byte) := if bs = [] then 0 else heap i

def beforeFill (v : Visible) (i : Nat) (bs : List Byte) : Code :=
  if bs = [] then .done () else fresh v (heap i) bs.length

def readInput (v : Visible) (i id dst : Nat) (bs : List Byte) : Code :=
  load v 880 4 fun inside =>
    if inside = 0 ∧ bs.length ≤ 8 then
      seq (beforeFill v i bs) (LocalCInput.program v (block i) id dst bs)
    else .stop

structure Target (id dst : Nat) : Prop where
  idRange : 6992 ≤ id ∧ id+8 ≤ 7008
  location : dst = 24 ∨ dst = 7008

def Spared (i id dst j : Nat) :=
  Far i j ∧ ¬inside ⟨id,8⟩ j ∧ ¬inside ⟨dst,24⟩ j

structure Object (v : Visible) (m : Memory) (i dst : Nat) (bs : List Byte) : Prop where
  live : Readable m dst 24
  fields : metadata m dst = ⟨address i bs,bs.length,bs.length⟩
  bytes : Readable m (address i bs) bs.length
  value : data m dst = bs
  limit : bs.length ≤ 8
  reg : bs ≠ [] → Registered v m i bs.length

structure Returned (v : Visible) (m u : Memory) (i id dst : Nat) (bs : List Byte) : Prop where
  pool : Pool v u (used i bs)
  obj : Object v u i dst bs
  idWord : word v u id 8 = some (if bs = [] then 0 else i+1)
  frame : ∀ j, Spared i id dst j → u j = m j

variable {m u t : Memory} {v : Visible} {i id dst k : Nat} {bs : List Byte}

theorem Object.descriptor (obj : Object v m i dst bs) (count : used i bs ≤ k) :
    Descriptor v m k dst := by
  by_cases nil : bs = []
  · subst bs
    exact .inl obj.fields
  have h := obj.reg nil
  have len : 1 ≤ bs.length := List.length_pos_iff.mpr nil
  rw [used,if_neg nil] at count
  have image := obj.fields
  rw [address,if_neg nil] at image
  exact .inr ⟨i,_,count,len,obj.limit,image,h.size,h.identity⟩

theorem beforeInserts (v : Visible) (i : Nat) (bs : List Byte) :
    Inserts v (beforeFill v i bs) (beforeFill v i bs) := by
  unfold beforeFill
  split
  · exact .done
  unfold fresh
  split
  · exact .stop
  apply LocalCHash.loadInserts
  intro l
  split
  · apply LocalCHash.joinInserts (reserveInserts ..)
    split
    · exact .stop
    · exact enrollInserts ..
  · exact .stop

structure Prepared (v : Visible) (m u : Memory) (i : Nat) (bs : List Byte) : Prop where
  pool : Pool v u (used i bs)
  allocated : bs ≠ [] → Registered v u i bs.length ∧ Writable u (heap i) bs.length
  frame : ∀ j, Far i j → u j = m j

theorem prepare (p : Policy) (pool : Pool v m i) (idx : i < 2) (limit : bs.length ≤ 8) :
    ∃ u, Run v p (beforeFill v i bs) m u ∧ Prepared v m u i bs := by
  by_cases nil : bs = []
  · rw [beforeFill,if_pos nil]
    exact ⟨m,Run.skip,⟨by rw [used,if_pos nil];exact pool,fun h => (h nil).elim,fun _ _ => rfl⟩⟩
  obtain ⟨u,ran,done⟩ := freshRun p pool idx (List.length_pos_iff.mpr nil) limit
  rw [beforeFill,if_neg nil]
  exact ⟨u,ran,⟨by rw [used,if_neg nil];exact done.pool,fun _ =>
    ⟨done.registered,done.grant⟩,done.frame⟩⟩

theorem inputStart (ready : Prepared v m u i bs) (idx : i < 2)
    (limit : bs.length ≤ 8) (target : Target id dst) :
    LocalCInput.Start v u (block i) id dst (address i bs) (i+1) bs := by
  have stat := ready.pool.s
  obtain ⟨⟨lo,hi⟩,loc⟩ := target
  refine ⟨limit,stat.pub (by omega),stat.space (by omega),stat.pub (by omega),
    stat.space (by omega),by omega,fun h => if_pos h,?_⟩
  intro pos
  obtain ⟨reg,grant⟩ := ready.allocated pos
  rw [address,if_neg pos]
  have heapRange : 8192 ≤ heap i ∧ heap i+8 ≤ 8208 := by unfold heap; omega
  have blockRange : 896 ≤ block i ∧ block i+40 ≤ 4096 := by unfold block; omega
  exact ⟨reg.pointer,reg.identity,stat.pub (by omega),stat.space (by omega),stat.pub (by omega),
    grant,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

abbrev Filled (v : Visible) (m u : Memory) (i id dst : Nat) (bs : List Byte) :=
  LocalCInput.Done v m u (block i) id dst (address i bs) (i+1) bs

theorem fillMap (w : Filled v m u i id dst bs) : Mapped m u := by
  intro j old
  have now {a n : Nat} (hit : inside ⟨a,n⟩ j) (ok : Writable u a n) : u j ≠ .freed := by
    change a ≤ j ∧ j < a+n at hit
    simpa only [Nat.add_sub_of_le hit.1] using ok (j-a) (by omega)
  by_cases orig : inside ⟨block i+24,bs.length⟩ j
  · exact now orig (readableSpace w.original)
  by_cases hp : inside ⟨address i bs,bs.length⟩ j
  · exact now hp (readableSpace w.bytes)
  by_cases ids : inside ⟨id,8⟩ j
  · exact now ids (LocalCHash.wordWritable w.identity)
  by_cases desc : inside ⟨dst,24⟩ j
  · exact now desc (readableSpace w.live)
  rwa [w.frame j orig hp ids desc]

theorem unchanged (w : Filled v m u i id dst bs) (limit : bs.length ≤ 8)
    (j : Nat) (ok : Spared i id dst j) : u j = m j := by
  obtain ⟨⟨⟨_,_,blk,_⟩,hp⟩,idFree,dstFree⟩ := ok
  apply w.frame j _ _ idFree dstFree
  · simp only [inside]; omega
  · unfold address
    split
    · rename_i nil
      simp [nil,inside]
    · simp only [inside]; omega

theorem poolAfter (w : Filled v m u i id dst bs) (old : Pool v m (used i bs))
    (idx : i < 2) (limit : bs.length ≤ 8) (target : Target id dst) :
    Pool v u (used i bs) ∧ (∀ j, j < 2 → Same m u (block j) 24) := by
  obtain ⟨⟨lo,hi⟩,loc⟩ := target
  have same (j : Nat) (range : 864 ≤ j ∧ j < 896 ∨
      (∃ a, a < 2 ∧ block a ≤ j ∧ j < block a+24) ∨ heap (used i bs) ≤ j) : u j = m j := by
    unfold block heap at range
    have h : i ≤ used i bs := by unfold used; split <;> omega
    apply w.frame
    · simp only [block,inside]; rcases range with _ | ⟨a,_,_,_⟩ | _ <;> omega
    · simp only [inside,address]
      by_cases nil : bs = []
      · simp [nil]
      · rw [if_neg nil]
        rw [used,if_neg nil] at range
        unfold heap
        rcases range with _ | ⟨a,_,_,_⟩ | _ <;> omega
    · simp only [inside];rcases range with _ | ⟨a,_,_,_⟩ | _ <;> omega
    · simp only [inside];rcases range with _ | ⟨a,_,_,_⟩ | _ <;> omega
  have kept (j : Nat) (h : j < 2) : Same m u (block j) 24 :=
    fun l hl => same _ (.inr (.inl ⟨j,h,by omega,by omega⟩))
  have globals (a : Nat) (lower : 864 ≤ a) (upper : a+8 ≤ 896) : Same m u a 8 :=
    fun l hl => same _ (.inl (by omega))
  refine ⟨⟨⟨old.s.after (fillMap w), (globals 864 (by decide) (by decide)).wordAt old.live,
    (globals 872 (by decide) (by decide)).wordAt old.serial,
    (globals 888 (by decide) (by decide)).wordAt old.tick⟩,old.bounded,?_,?_⟩, kept⟩
  · intro j hj
    have head : Same m u (block j) 8 := fun l hl =>
      kept j (Nat.lt_of_lt_of_le hj old.bounded) l (by omega)
    exact head.wordAt (old.slots j hj)
  · intro j hj lt
    rw [same _ (.inr (.inr hj))]
    exact old.free j hj lt

theorem read (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (outside : word v m 880 4 = some 0)
    (limit : bs.length ≤ 8) (target : Target id dst) :
    ∃ u, Run v p (readInput v i id dst bs) m u ∧ Returned v m u i id dst bs := by
  obtain ⟨u,first,ready⟩ := prepare p pool idx limit
  obtain ⟨add,t,es,ran,w⟩ := LocalCInput.check p (inputStart ready idx limit target)
  obtain ⟨after,kept⟩ := poolAfter w ready.pool idx limit target
  refine ⟨t,?_,after,⟨w.live,w.fields,w.bytes,w.data,limit,
    fun pos => (ready.allocated pos).1.keep (kept i idx)⟩,w.identity,?_⟩
  · unfold readInput
    apply Run.read outside
    · intro b
      split
      · exact LocalCHash.joinInserts first.added add
      · exact .stop
    rw [if_pos ⟨rfl,limit⟩]
    exact first.thenDo ⟨add,es,ran⟩
  · intro j ok
    exact (unchanged w limit j ok).trans (ready.frame _ ok.1)

run_cmd do
  checkNativeProofAxioms ``Object.descriptor
  checkNativeProofAxioms ``beforeInserts
  checkNativeProofAxioms ``prepare
  checkNativeProofAxioms ``inputStart
  checkNativeProofAxioms ``fillMap
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``poolAfter
  checkNativeProofAxioms ``read

end NativeProof.LocalCPrepare
