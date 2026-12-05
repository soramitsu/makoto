import CrcWideTransfers
namespace Norito.Release.CrcReadWide
open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Schedule Norito.Crc64Machine
open CrcLaneDecode (remW)
open CrcReadLaneTail (Regs Count)
set_option maxRecDepth 16000

def chunks : (k : Nat) → (bs : List (BitVec 8)) → 16*k≤bs.length → List Chunk
  | 0, _, _ => []
  | k+1, bs, fit =>
    CrcReadLaneTail.chunk bs (by omega) :: chunks k (bs.drop 16) (by simp;omega)

theorem chunkCount (k : Nat) (bs : List (BitVec 8)) (room : 16*k≤bs.length) :
    (chunks k bs room).length=k := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => simp [chunks,ih]

theorem chunkSplit (k : Nat) (bs : List (BitVec 8)) (room : 16*k≤bs.length) :
    (chunks k bs room).flatMap Chunk.bytes ++ bs.drop (16*k)=bs := by
  induction k generalizing bs with
  | zero => simp [chunks]
  | succ k ih =>
    have rest : 16*k ≤ (bs.drop 16).length := by simp;omega
    simp only [chunks,List.flatMap_cons,List.append_assoc]
    rw [show bs.drop (16*(k+1))=(bs.drop 16).drop (16*k) by rw [List.drop_drop];congr 1;omega,
      ih _ rest,CrcReadLaneTail.chunkBytes]

def widePC (p : Nat) := [675,677,683,691,701,777,821,822,862,863,865,893,914,934,945].contains p

theorem wideLocal {p q a kids} (domain : widePC p=true) (tag : CrcLaneImage.block p=some (a,kids))
    (legal : q∈kids) (s : Regs) (valid : cfg p s) (cs : List Chunk) (bs : List (BitVec 8))
    (count : cs.length=CrcReadSchedule.amount a/16) :
    (widePC q=true ∨ q=950) ∧ transition p q a s cs bs := by
  simp [widePC] at domain
  rcases domain with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change some (CrcLanes.Action.hold,[950, 677]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b675 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.load 7,[863, 683]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b677 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.load 8,[777, 691]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b683 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.hold,[701]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b691 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide
  · change some (CrcLanes.Action.absorb 16,[701, 777]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b701 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.merge 8,[865, 821]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b777 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.hold,[822]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b821 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide
  · change some (CrcLanes.Action.absorb 8,[822, 862]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b822 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.hold,[865]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b862 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide
  · change some (CrcLanes.Action.hold,[865]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b863 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide
  · change some (CrcLanes.Action.merge 4,[914, 893]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b865 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.absorb 4,[914]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b893 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide
  · change some (CrcLanes.Action.merge 2,[945, 934]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b914 s q cs bs valid legal count⟩
    rcases legal with rfl|rfl <;> decide
  · change some (CrcLanes.Action.absorb 2,[945]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b934 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide
  · change some (CrcLanes.Action.merge 1,[950]) = _ at tag
    cases tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
    refine ⟨?_,b945 s q cs bs valid legal count⟩
    rcases legal with rfl <;> decide

/-- Every wider vector step follows the exact decoded branch and updates the live
    data registers from the caller's next physical chunks. At the join, the
    existing single-lane proof executes the final reads and Barrett reduction. -/
inductive Trace : Nat → Count → Regs → List (BitVec 8) → Regs → List (BitVec 8) → Prop
  | tail (joined : CrcReadLaneTail.Joined 950 c s bs t f rest (remW (f.v 1))) :
      Trace 950 c s bs f rest
  | more {p c s q d t a kids cs bs final rest}
      (code : CrcReadSchedule.step p c=some (q,d))
      (effect : exec p s (input p cs)=some t) (tag : CrcLaneImage.block p=some (a,kids)) (legal : q∈kids)
      (regs : CrcLaneDecode.RegisterStep p a (live p s) (cs.flatMap Chunk.bytes ++ bs) (live q t) bs)
      (next : Trace q d t bs final rest) :
      Trace p c s (cs.flatMap Chunk.bytes ++ bs) final rest

theorem read {p c s bs f rest prior initial}
    (initialRead : CrcCopyResult.Read prior initial p (live p s) bs) (trace : Trace p c s bs f rest) :
    CrcCopyResult.Read prior initial 973 [remW (f.v 1)] rest := by
  induction trace with
  | tail joined => exact CrcReadLaneTail.readResult initialRead joined
  | more _ _ tag ok regs _ ih => exact ih (.step initialRead tag ok regs)

theorem execute {p n c} (wide : widePC p=true ∨ p=950) (good : CrcReadSchedule.inv p n c)
    (s : Regs) (config : cfg p s) (bs : List (BitVec 8))
    (bound : CrcReadSchedule.used p c + bs.length=n) :
    ∃ f rest, Trace p c s bs f rest ∧ rest.length<16 ∧
      CrcLaneDecode.Finish 973 (remW (f.v 1)) (remW (f.v 1)) := by
  by_cases last : p=950
  · subst p
    have same : c.left=bs.length := by
      have total := good.1
      change c.ptr+0+bs.length=n at bound
      omega
    obtain ⟨t,f,rest,path,count,small,finish⟩ := CrcReadLaneTail.fromTail c s bs same config.1
    exact ⟨f,rest,.tail path,by omega,finish⟩
  · have prior := wide.resolve_right last
    have openPC : p≠CrcLaneImage.readExit := by rintro rfl; exact (by decide : widePC CrcLaneImage.readExit ≠ true) prior
    obtain ⟨q,d,a,kids,r,fall,control,tag,taken,_,_,advance,inBounds,inv,desc⟩ := CrcReadSchedule.laws good openPC
    let k := CrcReadSchedule.amount a / 16
    have width : 16*k=CrcReadSchedule.amount a := by cases a <;> simp [k,CrcReadSchedule.amount]
    have fit : 16*k≤bs.length := by omega
    let cs := chunks k bs fit
    let suffix := bs.drop (16*k)
    obtain ⟨nextPC,t,effects,config',regs⟩ := wideLocal prior tag taken s config cs suffix (chunkCount ..)
    have size : CrcReadSchedule.used q d+suffix.length=n := by simp [suffix];omega
    obtain ⟨f,rest,trace,small,finish⟩ := execute nextPC inv t config' suffix size
    have full := Trace.more control effects tag taken regs trace
    rw [show cs.flatMap Chunk.bytes ++ suffix=bs from chunkSplit ..] at full
    exact ⟨f,rest,full,small,finish⟩
termination_by CrcReadSchedule.measure n p c

/-- No vector trace is assumed. The sole register inputs at the first SIMD branch
    are the seed in Q1 and the coefficient registers initialized by the prelude. -/
theorem fromEntry (v : Regs) (bs : List (BitVec 8)) (small : bs.length<2^64)
    (tmp : Option Nat) (config : CrcReadLaneTail.coeffs v) :
    ∃ f rest, Trace 675 ⟨0,bs.length,tmp⟩ v bs f rest ∧ rest.length<16 ∧
      CrcCopyResult.Read (remW (v.v 1)) bs 973 [remW (f.v 1)] rest ∧
      CrcLaneDecode.Finish 973 (remW (f.v 1)) (remW (f.v 1)) := by
  obtain ⟨f,rest,trace,tail,finish⟩ := execute (p:=675) (n:=bs.length) (c:=⟨0,bs.length,tmp⟩)
    (Or.inl (by decide)) ⟨Nat.zero_add _,small,trivial⟩ v ⟨config,trivial⟩ bs (Nat.zero_add _)
  exact ⟨f,rest,trace,tail,read .entry trace,finish⟩


theorem pendingSuffix {seed initial p lanes rest}
    (r : CrcCopyResult.Read seed initial p lanes rest) : rest <:+ initial := by
  induction r with
  | entry => exact ⟨[],rfl⟩
  | step _ _ _ regs ih =>
    apply List.IsSuffix.trans _ ih
    cases CrcLaneDecode.projection regs with
    | hold => exact ⟨[],rfl⟩
    | load _ _ cs => exact ⟨cs.flatMap Chunk.bytes,rfl⟩
    | merge => exact ⟨[],rfl⟩
    | absorb _ cs _ _ _ => exact ⟨cs.flatMap Chunk.bytes,rfl⟩

theorem finalX8 {p c s bs f rest} (trace : Trace p c s bs f rest) :
    CrcReadLaneTail.final f=some (remW (f.v 1)) := by
  have endWord {p c s bs t f rest x} (path : CrcReadLaneTail.Joined p c s bs t f rest x) :
      CrcReadLaneTail.final f=some x := by
    induction path with
    | finish _ ran => exact ran
    | more _ _ _ _ _ _ ih => exact ih
  induction trace with
  | tail joined => exact endWord joined
  | more _ _ _ _ _ _ ih => exact ih

/-- Read-only helper refinement for every permitted 64-bit length in the SIMD
    region. The actual prefix supplies the Q1 seed and initialized coefficients;
    source bytes after private stack saves determine all remaining lane loads. -/
theorem vectorCall (orig : Norito.Release.CrcCopy.Mem) (src : Int) (n : Nat)
    (stack size : Int) (afterSave : Norito.Release.CrcCopy.Mem)
    (saved : CrcCopyResult.saved orig afterSave stack size)
    (privateStack : src+n≤stack ∨ stack+size≤src) (large : 16≤n) (fit : n≤2^64-1)
    (v : Regs) (tmp : Option Nat) (cfg : CrcReadLaneTail.coeffs v)
    (seed : remW (v.v 1) = CrcCopyResult.seed ((CrcCopyResult.bytes orig src n).take (CrcCopyResult.head n)) (n%16)) :
    let bs := (CrcCopyResult.bytes afterSave src n).drop (CrcCopyResult.head n)
    ∃ w rest, Trace 675 ⟨0,bs.length,tmp⟩ v bs w rest ∧ rest.length<16 ∧
      rest=bs.drop (bs.length-rest.length) ∧ CrcReadLaneTail.final w=some (remW (w.v 1)) ∧
      CrcCopyResult.Run orig src none n stack size (CrcCopyResult.tailReg rest (remW (w.v 1))) afterSave := by
  let bs := (CrcCopyResult.bytes afterSave src n).drop (CrcCopyResult.head n)
  have room : bs.length<2^64 := by simp [bs,CrcCopyResult.bytes];omega
  obtain ⟨w,rest,joined,short,r,finish⟩ := fromEntry v bs room tmp cfg
  have exactBytes := List.suffix_iff_eq_drop.mp (pendingSuffix r)
  have input : CrcCopyResult.bytes afterSave src n = CrcCopyResult.bytes orig src n := by
    unfold CrcCopyResult.bytes
    apply List.map_congr_left
    intro i member
    have bound := List.mem_range.mp member
    apply saved
    unfold CrcCopy.outside
    omega
  dsimp only [bs] at r
  rw [input,seed] at r
  exact ⟨w,rest,joined,short,exactBytes,finalX8 joined,.longRead rfl afterSave saved large r finish short⟩


private theorem chunkBytesLength (cs : List Chunk) : (cs.flatMap Chunk.bytes).length = 16*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Chunk.bytes,c.lowWidth,c.highWidth,ih];omega

private theorem consumed {p a l bs l' rest} (regs : CrcLaneDecode.RegisterStep p a l bs l' rest) :
    bs.length=CrcReadSchedule.amount a+rest.length := by
  cases CrcLaneDecode.projection regs with
  | hold => simp [CrcReadSchedule.amount]
  | load => simp only [List.length_append,CrcReadSchedule.amount,chunkBytesLength]
  | merge => simp [CrcReadSchedule.amount]
  | absorb _ _ _ count _ => simp only [List.length_append,CrcReadSchedule.amount,chunkBytesLength,count]

private theorem nextCount {p n c q d a kids l bs l' rest}
    (good : CrcReadSchedule.inv p n c) (bytes : CrcReadSchedule.used p c+bs.length=n)
    (code : CrcReadSchedule.step p c=some (q,d)) (tag : CrcLaneImage.block p=some (a,kids))
    (regs : CrcLaneDecode.RegisterStep p a l bs l' rest) :
    CrcReadSchedule.inv q n d ∧ CrcReadSchedule.used q d+rest.length=n := by
  have openPC : p≠CrcLaneImage.readExit := by
    rintro rfl; change none=some (a,kids) at tag; contradiction
  obtain ⟨q',d',a',kids',_,_,control,rule,_,_,_,advance,_,next,_⟩ := CrcReadSchedule.laws good openPC
  rw [code] at control
  rw [tag] at rule
  cases control
  cases rule
  exact ⟨next,by have := consumed regs;omega⟩

/-- The Count belongs to the last executed branch, including the single-lane loop.
    Each constructor selects exactly the same successor and register evaluation as
    the indexed Trace. -/
inductive EndsAt : {p : Nat} → {c : Count} → {s : Regs} → {bs : List (BitVec 8)} →
    {f : Regs} → {rest : List (BitVec 8)} → Trace p c s bs f rest → Count → Prop
  | tail {path : CrcReadLaneTail.Joined 950 c s bs t f rest (remW (f.v 1))} : EndsAt (.tail path) t
  | more {p c s q d t a kids cs bs f rest z}
      {code : CrcReadSchedule.step p c=some (q,d)}
      {effect : exec p s (input p cs)=some t} {tag : CrcLaneImage.block p=some (a,kids)} {edge : q∈kids}
      {regs : CrcLaneDecode.RegisterStep p a (live p s) (cs.flatMap Chunk.bytes ++ bs) (live q t) bs}
      {next : Trace q d t bs f rest} (endState : EndsAt next z) :
      EndsAt (.more code effect tag edge regs next) z

private theorem lastCount {p c s bs t f rest x n} (path : CrcReadLaneTail.Joined p c s bs t f rest x)
    (good : CrcReadSchedule.inv p n c) (bytes : CrcReadSchedule.used p c+bs.length=n) :
    t.ptr=n-rest.length ∧ t.left=rest.length := by
  induction path with
  | finish code _ =>
    have same : CrcReadSchedule.step 961 _ = some (973,_) := code
    have hold (u : Count) : CrcReadSchedule.step 961 u = some (973,u) := by cases u;rfl
    rw [hold] at same
    cases same
    have total := good.1
    change _ + 0 + _ = n at bytes
    omega
  | more code _ tag _ regs _ ih =>
    obtain ⟨ok,size⟩ := nextCount good bytes code tag regs
    exact ih ok size

theorem endpoint {p c s bs f rest n} (trace : Trace p c s bs f rest)
    (good : CrcReadSchedule.inv p n c) (bytes : CrcReadSchedule.used p c+bs.length=n) :
    ∃ t, EndsAt trace t ∧ t.ptr=n-rest.length ∧ t.left=rest.length := by
  induction trace with
  | tail path => exact ⟨_,EndsAt.tail (path:=path),lastCount path good bytes⟩
  | more code effect tag edge regs next ih =>
    obtain ⟨ok,size⟩ := nextCount good bytes code tag regs
    obtain ⟨t,path,offset,count⟩ := ih ok size
    exact ⟨t,EndsAt.more (code:=code) (effect:=effect) (tag:=tag) (edge:=edge) (regs:=regs) (next:=next) path,offset,count⟩

theorem entryCount {v bs f rest tmp} (trace : Trace 675 ⟨0,bs.length,tmp⟩ v bs f rest)
    (fit : bs.length<2^64) :
    ∃ t, EndsAt trace t ∧ t.ptr=bs.length-rest.length ∧ t.left=rest.length :=
  endpoint trace ⟨Nat.zero_add _,fit,trivial⟩ (Nat.zero_add _)


/-- Each aligned physical Q load reads precisely its sixteen bytes at the decoded
    displacement. In the two deferred pointer-update blocks, debt is the distance
    between X10 and the first unconsumed byte. -/
theorem chunkWord (k : Nat) (bs : List (BitVec 8)) (room : 16*k≤bs.length)
    (i : Nat) (inside : i<k) :
    CrcLaneDecode.wordAt (chunks k bs room) i=CrcReadLaneTail.loaded (bs.drop (16*i)) := by
  induction k generalizing bs i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have fit : 16*k≤(bs.drop 16).length := by simp;omega
      change CrcLaneDecode.wordAt (chunks k (bs.drop 16) fit) i=_
      rw [ih _ fit _ (by omega),List.drop_drop]
      congr 2
      omega

theorem physicalLoad (p k : Nat) (bs : List (BitVec 8)) (room : 16*k≤bs.length)
    (i : Nat) (inside : i<k) :
    input p (chunks k bs room) (CrcReadSchedule.debt p+16*i) =
      CrcReadLaneTail.loaded (bs.drop (16*i)) := by
  simpa [input] using chunkWord k bs room i inside

open Lean in
run_cmd do
  for th in #[``physicalLoad,``fromEntry,``entryCount,``vectorCall,``swappedPmull,``shiftedLoad,``changedCoefficient] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected wide CRC axiom {ax}"

end Norito.Release.CrcReadWide
