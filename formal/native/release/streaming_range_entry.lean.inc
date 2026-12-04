namespace Norito.Release.StreamingRange
open Makoto.Crc64 Makoto.Crc64Fold

-- Decode the linked entry, both ABI return registers, the loop destinations,
-- and the page-relative read-only table. A changed condition or jump fails.
structure Plan where
  table : Nat
  deriving DecidableEq

def decodePlan (base : Nat) (raw : List Nat) : Option Plan := do
  guard (raw.length == 34)
  guard (raw.take 13 == [0xaa0003e8,0xd2800000,0xeb02007f,0x54000323,0xf9400429,0xaa0003e4,0xeb09007f,0x54000328,
                         0xeb020069,0x540002a9,0xf940002a,0x8b02014a,0x528001eb])
  let page : Nat ← raw[13]?
  let add : Nat ← raw[14]?
  guard (page &&& 0x9f00001f == 0x9000000c && add &&& 0xffc003ff == 0x9100018c)
  let imm : Nat := (page/32%2^19)*4+(page/2^29%4)
  let displacement : Int := if imm<2^20 then imm else (imm:Int)-2^21
  let table := (((base+52)/4096*4096:Nat):Int) + displacement*4096 + (add/1024%4096:Nat)
  guard (0 ≤ table && table+128 ≤ 2^64)
  guard (raw[15]? == some 0x52800020)
  guard (((raw.drop 16).take 9).mapM decodeData == some dataOps)
  guard (raw.drop 25 == [0xf1000529,0x54fffec1,0x14000004,0xaa0003e1,0xd65f03c0,0x52800020,0xaa0803e4,0xaa0403e1,0xd65f03c0])
  return ⟨table.toNat⟩

structure Args where
  seed : Word
  descriptor : Word
  start : Word
  stop : Word

structure Reply where
  tag : Word
  value : Word
  reads : List (Nat × Nat)

-- X0/X1 are the tag and value of Option<u64>. A rejected bound returns
-- zero in both registers. Only the positive path loads [X1] and the table.
inductive Start where
  | done (r : Reply) (cost : Nat)
  | loop (s : Cpu)

def enter (table : Word) (m : Mem) (a : Args) : Start :=
  if a.stop.toNat < a.start.toNat then .done ⟨0,0,[]⟩ 6 else
  let lengthPtr := (a.descriptor+8).toNat
  let n := m.word lengthPtr
  if n.toNat < a.stop.toNat then .done ⟨0,0,[(lengthPtr,8)]⟩ 10 else
  if a.stop.toNat ≤ a.start.toNat then .done ⟨1,a.seed,[(lengthPtr,8)]⟩ 14 else
  let p := (m.word a.descriptor.toNat) + a.start
  let count := a.stop-a.start
  let regs := fun r => match r with
    | 0 => 1 | 8 => a.seed | 9 => count | 10 => p | 11 => 15 | 12 => table | _ => 0
  .loop ⟨regs,[(a.descriptor.toNat,8),(lengthPtr,8)]⟩

-- A success leaves the body via B at word 27, MOV X4,X8, MOV X1,X4 and RET.
-- All argument and success-only setup instructions account for 16 words.
inductive Run (plan : Plan) (m : Mem) (slide : Nat) (a : Args) : Nat → Reply → Prop where
  | direct {r n} (startup : enter (BitVec.ofNat 64 (slide+plan.table)) m a = .done r n) : Run plan m slide a n r
  | stream {s dt t} (startup : enter (BitVec.ofNat 64 (slide+plan.table)) m a = .loop s)
      (exec : Trips m s dt t) : Run plan m slide a (16+dt+4) ⟨1,t.x 8,t.reads⟩

def correctReply (a : Args) (m : Mem) (ptr len : Nat) (r : Reply) : Prop :=
  if a.start.toNat ≤ a.stop.toNat ∧ a.stop.toNat ≤ len then
    r.tag = 1 ∧ r.value = consume m (a.stop.toNat-a.start.toNat) (ptr+a.start.toNat) a.seed
  else r.tag = 0 ∧ r.value = 0

def charge (a : Args) (len : Nat) := if a.stop.toNat < a.start.toNat then 6 else
  if len<a.stop.toNat then 10 else if a.stop.toNat=a.start.toNat then 14 else 20+11*(a.stop.toNat-a.start.toNat)

theorem total (plan : Plan) (slide : Nat) (m : Mem) (a : Args) (ptr len : Nat)
    (descriptor : a.descriptor.toNat+16 ≤ 2^64)
    (pointer : (m.word a.descriptor.toNat).toNat = ptr) (length : (m.word (a.descriptor.toNat+8)).toNat = len)
    (spanFit : ptr+len < 2^64) (tableFit : slide+plan.table+128 ≤ 2^64) (tbl : TableMapped m (slide+plan.table)) :
    ∃ r, Run plan m slide a (charge a len) r ∧ correctReply a m ptr len r ∧
      ∀ access ∈ r.reads, Allowed a.descriptor.toNat (ptr+a.start.toNat) (ptr+a.stop.toNat) (slide+plan.table) access := by
  let d := a.descriptor.toNat
  let tab := BitVec.ofNat 64 (slide+plan.table)
  let p := ptr+a.start.toNat
  let hi := ptr+a.stop.toNat
  have ds : (a.descriptor+8).toNat = d+8 := by
    change (a.descriptor.toNat+8)%2^64 = a.descriptor.toNat+8; omega
  have ts : tab.toNat = slide+plan.table := by
    change (slide+plan.table)%2^64 = _; omega
  have dl : (m.word (d+8)).toNat = len := length
  have hdr1 : Allowed d p hi (slide+plan.table) (d+8,8) := Or.inl ⟨rfl,Or.inr rfl⟩
  have hdr0 : Allowed d p hi (slide+plan.table) (d,8) := Or.inl ⟨rfl,Or.inl rfl⟩
  by_cases rev : a.stop.toNat < a.start.toNat
  · refine ⟨⟨0,0,[]⟩,?_,?_,by simp⟩
    · simp only [charge,if_pos rev]; apply Run.direct; simp [enter,rev]
    · simp [correctReply,show ¬a.start.toNat ≤ a.stop.toNat by omega]
  by_cases over : len < a.stop.toNat
  · refine ⟨⟨0,0,[(d+8,8)]⟩,?_,?_,?_⟩
    · simp only [charge,if_neg rev,if_pos over]; apply Run.direct; simp only [enter,if_neg rev,ds,dl,if_pos over]
    · simp [correctReply,show ¬a.stop.toNat ≤ len by omega]
    · simpa using hdr1
  by_cases zero : a.stop.toNat = a.start.toNat
  · refine ⟨⟨1,a.seed,[(d+8,8)]⟩,?_,?_,?_⟩
    · simp only [charge,if_neg rev,if_neg over,if_pos zero]; apply Run.direct
      simp only [enter,if_neg rev,ds,dl,if_neg over,if_pos (show a.stop.toNat ≤ a.start.toNat by omega)]
    · simp [correctReply,zero,show a.start.toNat ≤ len by omega,consume]
    · simpa using hdr1
  let regs : Nat → Word := fun r => match r with
    | 0 => 1 | 8 => a.seed | 9 => a.stop-a.start | 10 => m.word d + a.start | 11 => 15 | 12 => tab | _ => 0
  let s : Cpu := ⟨regs,[(d,8),(d+8,8)]⟩
  have pos : a.start.toNat < a.stop.toNat := by omega
  have en : enter tab m a = .loop s := by
    simp only [enter,if_neg rev,ds,dl,if_neg over,if_neg (show ¬a.stop.toNat ≤ a.start.toNat by omega)];rfl
  have ix : (s.x 10).toNat = p := by
    change ((m.word d).toNat+a.start.toNat)%2^64 = ptr+a.start.toNat; rw [pointer]; omega
  have num : (s.x 9).toNat = a.stop.toNat-a.start.toNat := by
    change (2^64-a.start.toNat+a.stop.toNat)%2^64 = _; have := a.start.isLt; have := a.stop.isLt; omega
  have tu : (s.x 12).toNat = slide+plan.table := ts
  have safe : Safe d p hi (s.x 12).toNat s := by
    rw [tu]; intro access member; simp only [s,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl; exact hdr0;exact hdr1
  cases eq : a.stop.toNat-a.start.toNat with
  | zero => omega
  | succ n =>
    have extent : p ≤ (s.x 10).toNat ∧ (s.x 10).toNat+(n+1)=hi := by dsimp [p,hi] at ix ⊢; omega
    obtain ⟨t,run,crc,_,_,ok⟩ := loopCorrect m d p hi n s (by omega) extent (by dsimp [hi];omega) rfl (tu ▸ tbl) (tu ▸ tableFit) safe
    refine ⟨⟨1,t.x 8,t.reads⟩,?_,?_,?_⟩
    · have path := Run.stream (plan:=plan) (slide:=slide) en run
      simp only [charge,if_neg rev,if_neg over,if_neg zero,eq]
      rw [show 20+11*(n+1) = 16+11*(n+1)+4 by omega]; exact path
    · simp only [correctReply,if_pos (show a.start.toNat ≤ a.stop.toNat ∧ a.stop.toNat ≤ len by omega),eq]
      exact ⟨True.intro,by rw [ix] at crc; exact crc⟩
    · simpa only [tu] using ok

end Norito.Release.StreamingRange
