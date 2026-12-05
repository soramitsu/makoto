import FieldWindows
import ScalarWindows

namespace Norito.Native.Diagnostics.FormatFaults
open FieldWindows (Code matchRule)
open ScalarWindows (succ Succ)
abbrev W := BitVec 64

def publicWords (helper : Nat) : List (Nat × Code) := [
  (0,[0xd10083ff,0xa9017bfd,0x910043fd,0xb81fc3bf,0xd1000ba3,0xd10013a4,
    .bl helper,0xa9417bfd,0x910083ff,0xd65f03c0])]
/-- Entry, UTF cache hits/misses, capacity-checked cursor, tag copy dispatch,
    body copy dispatch, CRC call and the four unrolled hexadecimal stores. -/
def helperWords (utf crc memcpy memmove : Nat) : List (Nat × Code) := [
  (0,[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,
    0x3dc00001,0x3dc00020,0xad0087e0,0x3dc00040,0x3d8003e0,0xf94017f7,
    0xf1001ae8,.cond 3 20,0xf9400ff6,0xeb160108,.cond 3 20,0xf94007f5,
    0xeb0802bf,.cond 9 28]),
  (20,[0xd2800000,0xd2800001,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,
    0x9101c3ff,0xd65f03c0]),
  (28,[0x39400068,.cb 0x34000008 33,0x39400460,.cb 0x35000000 44,.b 20,0x910043e0,
    0xd2800001,0xaa1603e2,0xaa0403f3,0xaa0303f4,.bl utf,0xaa1303e4,
    0x39000680,0x52800028,0x39000288,.cb 0x34000000 20]),
  (44,[0x39400088,.cb 0x34000008 49,0x39400480,.cb 0x35000000 58,.b 20,0x910003e0,
    0xd2800001,0xaa1503e2,0xaa0403f3,.bl utf,0x39000660,0x52800028,
    0x39000268,.cb 0x34000000 20]),
  (58,[0x910006d8,0x8b1802b3,0xeb16027f,.cond 9 261]),
  (62,[0xd10006c8,0xf94013f4,0xeb17011f,.cond 2 76,0xf9400be1,0xeb01029f,
    .cond 0 128,0xcb140028,0xeb010289,0x9a888128,0xeb16011f,.cond 2 88,
    0xeb01029f,.cond 9 125]),
  (76,[.cb 0xb4000016 128,0xd2800009,0xf9400be8,0xf10022df,.cond 3 117,0xcb08028a,
    0xf101015f,.cond 3 117,0xf10102df,.cond 2 92,0xd2800009,.b 106]),
  (88,[0xaa1403e0,0xaa1603e2,.bl memcpy,.b 128]),
  (92,[0x927ae6c9,0x9100810a,0x9100828b,0xaa0903ec,0xad7f0540,0xacc20d42,
    0xad3f0560,0xac820d62,0xf101018c,.cond 1 96,0xeb0902df,.cond 0 128,
    0xf27d0adf,.cond 0 117,0xaa0903ec,0x927df2c9,0xcb09018a,0x8b0c028b,
    0x8b0c010c,0xfc408580,0xfc008560,0xb100214a,.cond 1 111,0xeb0902df,
    .cond 0 128,0x8b09028a,0x8b090108,0xcb0902c9,0x3840150b,0x3800154b,
    0xf1000529,.cond 1 120,.b 128]),
  (125,[0xaa1403e0,0xaa1603e2,.bl memmove,0x52800748,0x38366a88]),
  (130,[.cb 0xb4000015 189,0xf94003e1,0x8b180280,0xeb01001f,.cond 0 189,0xcb000028,
    0xeb010009,0x9a888128,0xeb15011f,.cond 2 158,0xeb01001f,.cond 9 161]),
  (142,[0xeb1802ff,0x9a9882e8,0xaa3603e9,0xd10006aa,0x8b090108,0xeb0a011f,
    0x9a8a3108,0xf101011f,.cond 3 156,0x8b1402ca,0xcb010149,0x91000529,
    0xf101013f,.cond 2 164,0xd2800008,.b 178]),
  (158,[0xaa1503e2,.bl memcpy,.b 189,0xaa1503e2,.bl memmove,.b 189]),
  (164,[0x91000508,0xf2401509,0x5280080b,0x9a890169,0xcb090108,0x91008029,
    0x9100854a,0xaa0803eb,0xad7f0520,0xacc20d22,0xad3f0540,0xac820d42,
    0xf101016b,.cond 1 172,0x8b080029,0x8b16010a,0x9100054a,0xcb0802a8]),
  (182,[0xeb17015f,.cond 2 251,0x3840152b,0x382a6a8b,0x9100054a,0xf1000508,
    .cond 1 182]),
  (189,[0x910083e0,0xaa1303e1,.bl crc,0xeb17027f,.cond 2 271,0x52800468,
    0x38336a88]),
  (196,[0x91000669,0xeb17013f,.cond 2 241,0x2a0003e8,0xd34cfd0a,0x321c054b,
    0x1100dd4a,0x7140281f,0x9a8a316a,0x38296a8a]),
  (206,[0x91000a69,0xeb17013f,.cond 2 241,0xd3482d0a,0x321c054b,0x1100dd4c,
    0xf100295f,0x9a8c316a,0x38296a8a]),
  (215,[0x91000e69,0xeb17013f,.cond 2 241,0xd3441d0a,0x321c054b,0x1100dd4c,
    0xf100295f,0x9a8c316a,0x38296a8a]),
  (224,[0x91001269,0xeb17013f,.cond 2 241,0x92400d08,0x321c050a,0x1100dd0b,
    0xf100291f,0x9a8b3148,0x38296a88]),
  (233,[0x91001661,0x52800020,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,
    0x9101c3ff,0xd65f03c0])]

def certificate (pub helper : Array Nat) (start pc utf crc memcpy memmove : Nat) : Bool :=
  pub.size == 10 && helper.size == 241 && (publicWords pc).all (matchRule pub start) &&
    (helperWords utf crc memcpy memmove).all (matchRule helper pc)

structure Args where
  out : W
  cap : W
  tag : W
  tagLen : W
  body : W
  bodyLen : W

abbrev limit : Nat := 2^64
/-- A mutable output slice has a nonwrapping range and does not overlap either input loan.
    The two read-only loans may coincide. Empty slices impose no separation. -/
def apart (dst cap src len : Nat) :=
  len = 0 ∨ src + len ≤ dst ∨ dst + cap ≤ src

def valid (a : Args) :=
  a.out.toNat + a.cap.toNat ≤ limit ∧
  apart a.out.toNat a.cap.toNat a.tag.toNat a.tagLen.toNat ∧
  apart a.out.toNat a.cap.toNat a.body.toNat a.bodyLen.toNat

/-- SUB/SUBS and unsigned CSEL HI form the absolute pointer distance. -/
def gap (d s : Nat) := if d > s then d-s else s-d

/-- The two SUB results are unsigned machine words. CSEL HI selects the
    nonwrapping difference even when only the discarded subtraction wrapped. -/
theorem gapOfWords (dst src : W) :
    (if dst > src then dst-src else src-dst).toNat = gap dst.toNat src.toNat := by
  by_cases h : dst > src
  · have order : src ≤ dst := by exact BitVec.le_of_lt h
    have gt : dst.toNat > src.toNat := h
    simp only [if_pos h,gap,if_pos gt,BitVec.toNat_sub_of_le order]
  · have order : dst ≤ src := by exact BitVec.not_lt.mp h
    have gt : ¬ dst.toNat > src.toNat := h
    simp only [if_neg h,gap,if_neg gt,BitVec.toNat_sub_of_le order]

private theorem separated {out cap src len offset : Nat} (span : offset + len ≤ cap)
    (pos : 0 < len) (separation : apart out cap src len) :
    out+offset ≠ src ∧ len ≤ gap (out+offset) src := by
  unfold apart at separation
  unfold gap
  split <;> omega

/-- Live results of the matching SUBS/CMP/CB instructions. X23, X22, X21 and X19
    respectively preserve output length, tag length, body length and the ending cursor
    across UTF, memcpy and CRC calls. Untracked branches admit either successor. -/
def flagAt (modulus : Nat) (a : Args) (pc : Nat) : Bool :=
  let c := a.cap.toNat
  let t := a.tagLen.toNat
  let b := a.bodyLen.toNat
  let atBody := (t+1)%modulus
  let endAt := (atBody+b)%modulus
  let dst := (a.out.toNat+atBody)%modulus
  if pc == 13 then decide (c < 6) else
  if pc == 16 then decide (c-6 < t) else
  if pc == 19 then decide (b ≤ c-6-t) else
  if pc == 61 then decide (endAt ≤ t) else
  if pc == 65 then decide (c ≤ (t+modulus-1)%modulus) else
  if pc == 68 then decide (a.out.toNat = a.tag.toNat) else
  if pc == 73 then decide (t ≤ gap a.out.toNat a.tag.toNat) else
  if pc == 76 then decide (t = 0) else
  if pc == 130 then decide (b = 0) else
  if pc == 134 then decide (dst = a.body.toNat) else
  if pc == 139 then decide (b ≤ gap dst a.body.toNat) else
  if pc == 193 then decide (c ≤ endAt) else
  if pc == 198 then decide (c ≤ (endAt+1)%modulus) else
  if pc == 208 then decide (c ≤ (endAt+2)%modulus) else
  if pc == 217 then decide (c ≤ (endAt+3)%modulus) else
  if pc == 226 then decide (c ≤ (endAt+4)%modulus) else
  false

abbrev flag := flagAt limit

inductive Mode | small | tagTooLong | bodyTooLong | fits (emptyTag emptyBody : Bool)
  deriving DecidableEq

def plan : Mode → List (Nat × Bool)
  | .small => [(13,true)]
  | .tagTooLong => [(13,false),(16,true)]
  | .bodyTooLong => [(13,false),(16,false),(19,false)]
  | .fits et eb => [(13,false),(16,false),(19,true),(61,false)] ++
      (if et then [(65,true),(76,true)] else [(65,false),(68,false),(73,true)]) ++
      (if eb then [(130,true)] else [(130,false),(134,false),(139,true)]) ++
      [(193,false),(198,false),(208,false),(217,false),(226,false)]

private theorem initialFlags (modulus : Nat) (x : Args) (m : Mode) :
    (∀ e ∈ plan m, flagAt modulus x e.1 = e.2) → ∀ pc b, (pc,b) ∈ plan m → flagAt modulus x pc = b :=
  fun h _ _ mem => h _ mem

private theorem emptyAll {α : Type} (p : α → Prop) : (∀ e ∈ ([] : List α), p e) ↔ True := by simp

private theorem partitionAt (modulus : Nat) (x : Args)
    (bound : x.cap.toNat < modulus) (wrap : x.out.toNat+x.cap.toNat ≤ modulus)
    (tagApart : apart x.out.toNat x.cap.toNat x.tag.toNat x.tagLen.toNat)
    (bodyApart : apart x.out.toNat x.cap.toNat x.body.toNat x.bodyLen.toNat) :
    ∃ m, ∀ pc b, (pc,b) ∈ plan m → flagAt modulus x pc = b := by
  by_cases small : x.cap.toNat < 6
  · refine ⟨.small, initialFlags _ _ _ ?_⟩
    simp [plan,flagAt,small]
  by_cases tag : x.cap.toNat-6 < x.tagLen.toNat
  · refine ⟨.tagTooLong, initialFlags _ _ _ ?_⟩
    simp [plan,flagAt,small,tag]
  by_cases bodyToo : ¬ x.bodyLen.toNat ≤ x.cap.toNat-6-x.tagLen.toNat
  · refine ⟨.bodyTooLong, initialFlags _ _ _ ?_⟩
    simp [plan,flagAt,small,tag,bodyToo]
  have body : x.bodyLen.toNat ≤ x.cap.toNat-6-x.tagLen.toNat := by omega
  have t1 : x.tagLen.toNat+1 < modulus := by omega
  have sum : x.tagLen.toNat+1+x.bodyLen.toNat+4 < x.cap.toNat := by omega
  have addr : x.out.toNat+(x.tagLen.toNat+1) < modulus := by omega
  have last : ¬ x.tagLen.toNat+1+x.bodyLen.toNat ≤ x.tagLen.toNat := by omega
  have emptyBefore (et : x.tagLen.toNat=0) : x.cap.toNat ≤ (x.tagLen.toNat+modulus-1)%modulus := by
    rw [et]
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have nonemptyBefore (et : x.tagLen.toNat≠0) : ¬x.cap.toNat ≤ (x.tagLen.toNat+modulus-1)%modulus := by
    have eq : x.tagLen.toNat+modulus-1 = (x.tagLen.toNat-1)+modulus := by omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  have tagGap (et : x.tagLen.toNat≠0) := separated (offset := 0) (by omega : 0+x.tagLen.toNat ≤ x.cap.toNat) (by omega : 0<x.tagLen.toNat) tagApart
  have bodyGap (eb : x.bodyLen.toNat≠0) := separated (offset := x.tagLen.toNat+1) (by omega : _+x.bodyLen.toNat ≤ x.cap.toNat) (by omega : 0<x.bodyLen.toNat) bodyApart
  have before : ∀ n ≤ 4, ¬ x.cap.toNat ≤ (x.tagLen.toNat+1+x.bodyLen.toNat+n)%modulus := by
    intro n h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have enda := Nat.mod_eq_of_lt (show x.tagLen.toNat+1+x.bodyLen.toNat < modulus by omega)
  have tag1 := Nat.mod_eq_of_lt t1
  have dest := Nat.mod_eq_of_lt addr
  have before0 := before 0 (by decide)
  simp only [Nat.add_zero,enda] at before0
  have fixed : ∀ e ∈ ([(13,false),(16,false),(19,true),(61,false)] : List (Nat × Bool)),
      flagAt modulus x e.1 = e.2 := by
    simp only [List.forall_mem_cons, emptyAll, and_true, flagAt,Nat.reduceBEq, Bool.false_eq_true, if_false, if_true,tag1,enda,
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨small,tag,body,last⟩
  have suffix : ∀ e ∈ ([(193,false),(198,false),(208,false),(217,false),(226,false)] : List (Nat × Bool)),
      flagAt modulus x e.1 = e.2 := by
    simp only [List.forall_mem_cons,emptyAll,and_true,flagAt,Nat.reduceBEq, Bool.false_eq_true, if_false, if_true,tag1,enda,decide_eq_false_iff_not]
    exact ⟨before0,before 1 (by decide),before 2 (by decide),before 3 (by decide),before 4 (by decide)⟩
  have tagCase : ∀ e ∈ (if decide (x.tagLen.toNat=0) then [(65,true),(76,true)]
        else [(65,false),(68,false),(73,true)] : List (Nat × Bool)), flagAt modulus x e.1 = e.2 := by
    by_cases et : x.tagLen.toNat=0
    · rw [if_pos (decide_eq_true et)]
      simp only [List.forall_mem_cons,emptyAll,and_true,flagAt,Nat.reduceBEq, Bool.false_eq_true, if_false, if_true,decide_eq_true_eq]
      exact ⟨emptyBefore et, et⟩
    · rw [if_neg (by simpa using et)]
      obtain ⟨ne,g⟩ := tagGap et
      simp only [Nat.add_zero] at ne g
      simp only [List.forall_mem_cons,emptyAll,and_true,flagAt,Nat.reduceBEq, Bool.false_eq_true, if_false, if_true,decide_eq_false_iff_not,decide_eq_true_eq]
      exact ⟨nonemptyBefore et,ne,g⟩
  have bodyCase : ∀ e ∈ (if decide (x.bodyLen.toNat=0) then [(130,true)] else
       [(130,false),(134,false),(139,true)] : List (Nat × Bool)), flagAt modulus x e.1 = e.2 := by
    by_cases eb : x.bodyLen.toNat=0
    · rw [if_pos (decide_eq_true eb)]
      simpa only [List.forall_mem_cons,emptyAll,and_true,flagAt,Nat.reduceBEq, Bool.false_eq_true, if_false, if_true,decide_eq_true_eq] using eb
    · rw [if_neg (by simpa using eb)]
      obtain ⟨ne,g⟩ := bodyGap eb
      simp only [List.forall_mem_cons,emptyAll,and_true,flagAt,Nat.reduceBEq, Bool.false_eq_true, if_false, if_true,tag1,dest,
        decide_eq_false_iff_not,decide_eq_true_eq]
      exact ⟨eb,ne,g⟩
  refine ⟨.fits (decide (x.tagLen.toNat=0)) (decide (x.bodyLen.toNat=0)), initialFlags _ _ _ ?_⟩
  simpa only [plan,List.forall_mem_append] using And.intro (And.intro (And.intro fixed tagCase) bodyCase) suffix

theorem partition (x : Args) (abi : valid x) : ∃ m, ∀ pc b, (pc,b) ∈ plan m → flag x pc = b :=
  partitionAt limit x x.cap.isLt abi.1 abi.2.1 abi.2.2

/-- All ordinary edges come from decoding the actual instruction. A conditional whose
    input registers are not projected can take either edge, including cache-dependent paths. -/
inductive Run (raw : Array Nat) (a : Args) : Nat → Prop
  | entry : Run raw a 0
  | hop {pc w edges q} (prior : Run raw a pc) (fetched : raw[pc]? = some w)
      (decoded : succ pc w = some edges)
      (next : match edges with
        | .stop => False
        | .one next => q = next
        | .two l r => ∃ take : Bool, q = (if take then r else l) ∧
              (∀ m b, (pc,b) ∈ plan m → take = flag a pc)) : Run raw a q

def closedAt (raw : Array Nat) (nodes : List Nat) (m : Mode) (pc : Nat) : Bool :=
  match raw[pc]?.bind (succ pc) with
  | some .stop => true
  | some (.one q) => nodes.contains q
  | some (.two l r) =>
      (nodes.contains l || (plan m).contains (pc,true)) &&
      (nodes.contains r || (plan m).contains (pc,false))
  | none => false

def closed (raw : Array Nat) (nodes : List Nat) (m : Mode) : Bool :=
  nodes.contains 0 && nodes.all (fun pc => decide (pc < raw.size) && closedAt raw nodes m pc)

theorem within {raw a m nodes} (ok : closed raw nodes m = true)
    (consistent : ∀ pc b, (pc,b) ∈ plan m → flag a pc = b) {q} (trace : Run raw a q) :
    q < raw.size := by
  obtain ⟨entry,each⟩ := Bool.and_eq_true_iff.mp ok
  have all := List.all_eq_true.mp each
  have reached : q ∈ nodes := by
    induction trace with
    | entry => simpa using entry
    | @hop pc w edges q _ word decoded next ih =>
      have atPc := (Bool.and_eq_true_iff.mp (all pc ih)).2
      cases edges with
      | stop => exact False.elim next
      | one nr =>
        simp [closedAt,word,decoded] at atPc
        simpa only [next] using atPc
      | two l r =>
        simp [closedAt,word,decoded] at atPc
        obtain ⟨take,rfl,flags⟩ := next
        cases take with
        | false =>
          obtain here | impossible := atPc.1
          · exact here
          · have eq := (flags m true impossible).trans (consistent _ _ impossible)
            contradiction
        | true =>
          obtain here | impossible := atPc.2
          · exact here
          · have eq := (flags m false impossible).trans (consistent _ _ impossible)
            contradiction
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (all _ reached)).1

end Norito.Native.Diagnostics.FormatFaults
