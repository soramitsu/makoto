import SemanticsFlagThumb
import SemanticsFlagResult

/-! What each compiled decoder does on named blocks, for every machine. -/
namespace NiuePay.SemanticsFlagBlocks
open SemanticsFlagMachine SemanticsFlagImage SemanticsFlagHeap SemanticsFlagRuns SemanticsFlagThumb SemanticsFlagResult
open SemanticsMachine (Word Val Res Stop Ty)
open SemanticsBodies (Regs wide not_bit or_bit and_bit)
set_option autoImplicit false
set_option maxRecDepth 65536

/-- The five decoders: two encodings reach the body of SETPAN. -/
inductive Encoding
  | cfinv | axflag | xaflag | a1 | t1
  deriving DecidableEq

namespace Encoding
def index : Encoding → Fin 3909
  | cfinv => 2949 | axflag => 2912 | xaflag => 3901 | a1 => 2135 | t1 => 2136
def name : Encoding → String
  | cfinv => Cfinv | axflag => Axflag | xaflag => Xaflag | a1 => PanA1 | t1 => PanT1
def feature : Encoding → Fin 258
  | cfinv => 108 | axflag | xaflag => 131 | a1 | t1 => 51
def span : Encoding → String
  | cfinv => "src/instrs64.sail:6786.8-6786.32"
  | axflag => "src/instrs64.sail:2603.8-2603.32"
  | xaflag => "src/instrs64.sail:52901.8-52901.32"
  | a1 => "src/instrs32.sail:45943.8-45943.32"
  | t1 => "src/instrs32.sail:45966.8-45966.32"
def text : Encoding → Nat
  | cfinv => 12 | axflag => 13 | xaflag => 14 | a1 => 15 | t1 => 17
/-- The PAN bit of the two SETPAN encodings. -/
def bit (w : BitVec 32) : Encoding → BitVec 1
  | a1 => w.extractLsb' 9 1
  | _ => w.extractLsb' 3 1
/-- The Sail clause of the body. -/
def effect (w : BitVec 32) : Encoding → Regs → Regs
  | cfinv => SemanticsBodies.Sail.cfinv
  | axflag => SemanticsBodies.Sail.axflag
  | xaflag => SemanticsBodies.Sail.xaflag
  | a1 => SemanticsBodies.Sail.setpan (bit w a1)
  | t1 => SemanticsBodies.Sail.setpan (bit w t1)
def writes : Encoding → List Nat
  | cfinv => [0,19] | axflag | xaflag => [0,1,2,3,19] | a1 | t1 => [6,19]
end Encoding

/-- The machine word that reaches each decoder. CFINV, AXFLAG and XAFLAG do
not use theirs, so any word is allowed. -/
inductive Passes (w : BitVec 32) : Encoding → Word → Prop
  | cfinv (x) : Passes w .cfinv x
  | axflag (x) : Passes w .axflag x
  | xaflag (x) : Passes w .xaflag x
  | a1 : Passes w .a1 (wide (Encoding.bit w .a1))
  | t1 : Passes w .t1 (wide (Encoding.bit w .t1))

/-- PSTATE.IT is in an IT block, or the assertion of `UsingAArch32` fails. -/
def block (m : Machine) : Option Bool :=
  let any := m.feature 4 || m.feature 5 || m.feature 6 || m.feature 7
  if m.nrw = 0 then (if any then some false else none) else some (m.thumb == 1 && m.it.toNat % 16 != 0)

theorem set_same {f : Nat → Word} {n : Nat} {b : Bool} (eq : f n = bit b) : set1 f n b = f := by
  funext i
  unfold set1
  by_cases same : i = n
  · subst same; simp [eq]
  · have no : i.beq n = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact same
    simp [no]

theorem pair {β : Type} {f g : Bool → β} (h : [false,true].map f = [false,true].map g) (b : Bool) : f b = g b := by
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
  cases b
  · exact h.1
  · exact h.2

theorem pick {β : Type} {f g : Nat → β} {n : Nat} (h : (List.range n).map f = (List.range n).map g)
    {i : Nat} (lt : i < n) : f i = g i :=
  List.map_inj_left.mp h i (List.mem_range.mpr lt)

section
variable (m : Machine) (s : Strings) (known : Bool)

abbrev throwing (tag : Fin 8) (k : Nat) (n : Int) (slots : List (Option Area)) : Blocks :=
  (raised m tag n).blocks (notice tag.val) 2 [10,19,26,27] slots (thrown k)

abbrev passing (r : Regs) (n : Int) (written : List Nat) (slots : List (Option Area)) : Blocks :=
  ({m with regs := r, scratch := n} : Machine).blocks (record m.tag) 0 written slots
    (strings s.text.size s.payload.size m.tag)

/-- What a decoder does after its feature test, on blocks. -/
def Decided (k : Encoding) (w : BitVec 32) (r : SemanticsFlagRuns.Reply) : Prop :=
  ∃ slots written, (∀ i ∈ written, i ∈ k.writes) ∧ r = .ok (zero,
    if m.feature k.feature then passing m s (k.effect w m.regs) k.feature.val written slots
    else throwing m 6 k.text k.feature.val slots)

theorem cfinv_blocks (w : BitVec 32) (x : Word) : Decided m s .cfinv w (Run known Cfinv x (initial m s)) := by
  cases hit : m.feature 108 with
  | true =>
    have same : set1 (bits m) 108 true = bits m := set_same (by simp [bits,hit])
    have run := cfinv_on (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) x (record m.tag)
      (strings s.text.size s.payload.size m.tag) known
    rw [same,not_bit] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by rw [if_pos (show m.feature Encoding.cfinv.feature = true from hit)]; rfl)⟩
  | false =>
    have same : set1 (bits m) 108 false = bits m := set_same (by simp [bits,hit])
    have run := pick (pair (cfinv_off (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) s.text.size s.payload.size x) known) m.tag.isLt
    simp only [same] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by
      rw [if_neg (show ¬ m.feature Encoding.cfinv.feature = true by rw [show Encoding.cfinv.feature.val = 108 from rfl,hit]; simp)]
      rfl)⟩

theorem axflag_blocks (w : BitVec 32) (x : Word) : Decided m s .axflag w (Run known Axflag x (initial m s)) := by
  cases hit : m.feature 131 with
  | true =>
    have same : set1 (bits m) 131 true = bits m := set_same (by simp [bits,hit])
    have run := axflag_on (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) x (record m.tag)
      (strings s.text.size s.payload.size m.tag) known
    rw [same,not_bit,and_bit,or_bit] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by rw [if_pos (show m.feature Encoding.axflag.feature = true from hit)]; rfl)⟩
  | false =>
    have same : set1 (bits m) 131 false = bits m := set_same (by simp [bits,hit])
    have run := pick (pair (axflag_off (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) s.text.size s.payload.size x) known) m.tag.isLt
    simp only [same] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by
      rw [if_neg (show ¬ m.feature Encoding.axflag.feature = true by rw [show Encoding.axflag.feature.val = 131 from rfl,hit]; simp)]
      rfl)⟩

theorem xaflag_blocks (w : BitVec 32) (x : Word) : Decided m s .xaflag w (Run known Xaflag x (initial m s)) := by
  cases hit : m.feature 131 with
  | true =>
    have same : set1 (bits m) 131 true = bits m := set_same (by simp [bits,hit])
    have run := xaflag_on (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) x (record m.tag)
      (strings s.text.size s.payload.size m.tag) known
    rw [same,not_bit,not_bit,and_bit,and_bit,and_bit,or_bit] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by rw [if_pos (show m.feature Encoding.xaflag.feature = true from hit)]; rfl)⟩
  | false =>
    have same : set1 (bits m) 131 false = bits m := set_same (by simp [bits,hit])
    have run := pick (pair (xaflag_off (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) s.text.size s.payload.size x) known) m.tag.isLt
    simp only [same] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by
      rw [if_neg (show ¬ m.feature Encoding.xaflag.feature = true by rw [show Encoding.xaflag.feature.val = 131 from rfl,hit]; simp)]
      rfl)⟩

omit m s known in
theorem back (b : BitVec 2) : BitVec.ofNat 64 b.toNat = wide b := by
  revert b; decide

omit s known in
theorem setpan_words (v : BitVec 1) :
    panned m.regs.el.toNat (wide m.regs.pan) (wide v) = wide (SemanticsBodies.Sail.setpan v m.regs).pan := by
  have zero : ∀ e : BitVec 2, e.toNat = 0 ↔ e = 0 := by decide
  unfold panned SemanticsBodies.Sail.setpan SemanticsBodies.Sail.EL0
  by_cases h : m.regs.el = 0#2
  · simp [h]
  · simp [h,zero]

omit s known m in
theorem setpan_rest (v : BitVec 1) (r : Regs) : let q := SemanticsBodies.Sail.setpan v r
    q.c = r.c ∧ q.z = r.z ∧ q.v = r.v ∧ q.n = r.n ∧ q.el = r.el ∧ q.event = r.event ∧ q.cond = r.cond := by
  unfold SemanticsBodies.Sail.setpan
  dsimp only
  split <;> simp

omit known in
/-- The two states that `a1_on` and `called` return are those of the Sail clause. -/
theorem panned_blocks (v : BitVec 1) (slots : List (Option Area)) (written : List Nat) :
    image (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el) 0
      (panned m.regs.el.toNat (wide m.regs.pan) (wide v)) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) (record m.tag) 51 (bits m) 0 written slots
      (strings s.text.size s.payload.size m.tag) =
    passing m s (SemanticsBodies.Sail.setpan v m.regs) 51 written slots := by
  obtain ⟨hc,hz,hv,hn,hel,hev,hcond⟩ := setpan_rest v m.regs
  rw [setpan_words]
  unfold passing Machine.blocks
  dsimp only
  rw [hc,hz,hv,hn,hel,hev,hcond]
  rfl

omit m s known in
theorem pan_writes (el : Nat) : ∀ i ∈ panWrites el, i ∈ [6,19] := by
  unfold panWrites
  split <;> simp

theorem a1_blocks (w : BitVec 32) : Decided m s .a1 w (Run known PanA1 (wide (Encoding.bit w .a1)) (initial m s)) := by
  cases hit : m.feature 51 with
  | true =>
    have same : set1 (bits m) 51 true = bits m := set_same (by simp [bits,hit])
    have run := pick (a1_on (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n)
      (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) (wide (Encoding.bit w .a1)) (record m.tag)
      (strings s.text.size s.payload.size m.tag) known) m.regs.el.isLt
    simp only [same,back,panned_blocks] at run
    exact ⟨_,_,pan_writes _,run.trans (by rw [if_pos (show m.feature Encoding.a1.feature = true from hit)]; rfl)⟩
  | false =>
    have same : set1 (bits m) 51 false = bits m := set_same (by simp [bits,hit])
    have run := pick (pair (a1_off (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) m.scratch (bits m) s.text.size s.payload.size
      (wide (Encoding.bit w .a1))) known) m.tag.isLt
    simp only [same] at run
    exact ⟨_,_,fun _ mem => mem,run.trans (by
      rw [if_neg (show ¬ m.feature Encoding.a1.feature = true by rw [show Encoding.a1.feature.val = 51 from rfl,hit]; simp)]
      rfl)⟩

/-! ### The T32 decoder -/

def anyA64 (m : Machine) : Bool := m.feature 4 || m.feature 5 || m.feature 6 || m.feature 7

omit s known in
theorem first : ∃ i, i < 5 ∧ set4 (bits m) i = bits m ∧ (i = 4 ↔ anyA64 m = false) := by
  have one : ∀ n b, m.feature n = b → set1 (bits m) n b = bits m := fun n b h => set_same (by simp [bits,h])
  unfold anyA64
  cases h4 : m.feature 4 with
  | true => exact ⟨0,by omega,one 4 _ h4,by simp⟩
  | false =>
    cases h5 : m.feature 5 with
    | true => exact ⟨1,by omega,by simp only [set4,one 5 _ h5,one 4 _ h4],by simp⟩
    | false =>
      cases h6 : m.feature 6 with
      | true => exact ⟨2,by omega,by simp only [set4,one 6 _ h6,one 5 _ h5,one 4 _ h4],by simp⟩
      | false =>
        cases h7 : m.feature 7 with
        | true => exact ⟨3,by omega,by simp only [set4,one 7 _ h7,one 6 _ h6,one 5 _ h5,one 4 _ h4],by simp⟩
        | false => exact ⟨4,by omega,by simp only [set4,one 7 _ h7,one 6 _ h6,one 5 _ h5,one 4 _ h4],by simp⟩

omit s known in
theorem execution : ∃ j, j < 3 ∧ mode j (wide m.thumb) = wide m.thumb ∧ level j = wide m.nrw ∧
    (j = 0 ↔ m.nrw = 0) ∧ (j = 2 ↔ m.nrw = 1 ∧ m.thumb = 1) := by
  have all : ∀ n t : BitVec 1, ∃ j, j < 3 ∧ mode j (wide t) = wide t ∧ level j = wide n ∧
      (j = 0 ↔ n = 0) ∧ (j = 2 ↔ n = 1 ∧ t = 1) := by
    intro n t
    have hn : n = 0 ∨ n = 1 := by revert n; decide
    have ht : t = 0 ∨ t = 1 := by revert t; decide
    rcases hn with rfl | rfl
    · exact ⟨0,by omega,rfl,rfl,by simp,by simp⟩
    · rcases ht with rfl | rfl
      · exact ⟨1,by omega,rfl,rfl,by simp,by simp⟩
      · exact ⟨2,by omega,rfl,rfl,by simp,by simp⟩
  exact all _ _

omit m s known in
theorem in_block (it : BitVec 8) : nonzero (wide it) = SemanticsFlagHeap.bit (it.toNat % 16 != 0) := by
  have all : (List.range 256).map (fun i => nonzero (BitVec.ofNat 64 i)) =
      (List.range 256).map fun i => SemanticsFlagHeap.bit (i % 16 != 0) := by kernel_refl
  have one := pick all it.isLt
  have eq : BitVec.ofNat 64 it.toNat = wide it := by
    apply BitVec.eq_of_toNat_eq
    simp [wide]
  rwa [eq] at one

omit known in
/-- The decoder's own slots do not touch the state. -/
theorem framed (slots : List (Option Area)) :
    (⟨(initial m s).glob,slots,strings s.text.size s.payload.size m.tag⟩ : Blocks) =
      image (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
        (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
        (wide m.thumb) (wide m.nrw) (wide m.pending) (record m.tag) m.scratch (bits m) 0 [] slots
        (strings s.text.size s.payload.size m.tag) := by simp only [initial,Machine.blocks,image]

omit known in
theorem unframed : (⟨(initial m s).glob,[],strings s.text.size s.payload.size m.tag⟩ : Blocks) = initial m s := by
  simp only [initial,Machine.blocks,image]

/-- The result of the T32 decoder for each result of `InITBlock`. -/
def Answered (w : BitVec 32) : Option Bool → Prop
  | none => Run known PanT1 (wide (Encoding.bit w .t1)) (initial m s) = .error .aborted
  | some true => ∃ n slots, Run known PanT1 (wide (Encoding.bit w .t1)) (initial m s) = .ok (zero,throwing m 7 16 n slots)
  | some false => Decided m s .t1 w (Run known PanT1 (wide (Encoding.bit w .t1)) (initial m s))

theorem t1_blocks (w : BitVec 32) (b : Option Bool) (answer : block m = b) : Answered m s known w b := by
  obtain ⟨i,hi,same4,last⟩ := first m
  obtain ⟨j,hj,thumb,nrw,low,high⟩ := execution m
  have start := opened known (wide (Encoding.bit w .t1)) (initial m s).glob (strings s.text.size s.payload.size m.tag)
  have ask := pick (pick (inside (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.pending) m.scratch (bits m) (wide (Encoding.bit w .t1)) known (record m.tag)
      (strings s.text.size s.payload.size m.tag)) hi) hj
  simp only [same4,thumb,nrw] at ask
  rw [unframed,framed m s (frame _),ask] at start
  clear ask
  have half : j / 2 < 2 := by omega
  have dichotomy : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide
  cases b with
  | none =>
    have facts : i = 4 ∧ j = 0 := by
      unfold block at answer
      split at answer
      · rename_i zero
        cases any : anyA64 m with
        | false => exact ⟨last.mpr any,low.mpr zero⟩
        | true => simp only [anyA64] at any; simp [any] at answer
      · cases answer
    rw [if_pos facts] at start
    exact start
  | some b =>
    have open_ : ¬ (i = 4 ∧ j = 0) := by
      rintro ⟨four,zero⟩
      have any := last.mp four
      simp only [anyA64] at any
      simp [block,low.mp zero,any] at answer
    have value : (if j = 2 then nonzero (wide m.it) else 0) = SemanticsFlagHeap.bit b := by
      unfold block at answer
      by_cases two : j = 2
      · obtain ⟨one,t⟩ := high.mp two
        rw [if_pos two,in_block]
        simp only [one,t] at answer
        simpa using congrArg (fun o => SemanticsFlagHeap.bit (o.getD false)) answer
      · rw [if_neg two]
        by_cases zero : m.nrw = 0
        · simp only [zero,if_true] at answer
          split at answer <;> cases answer
          rfl
        · have one := (dichotomy m.nrw).resolve_left zero
          have t : m.thumb = 0 := (dichotomy m.thumb).resolve_right fun t => two (high.mpr ⟨one,t⟩)
          simp [one,t] at answer
          subst answer
          rfl
    rw [if_neg open_,value] at start
    cases b with
    | true =>
      have two : j / 2 = 1 := by
        by_cases two : j = 2
        · omega
        · rw [if_neg two] at value
          exact absurd value (by decide)
      rw [two] at start
      have run := pick (pair (pick (unpredictable (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n)
        (wide m.regs.el) (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond)
        (wide m.it) (wide m.thumb) (wide m.nrw) (wide m.pending) (asked i) (bits m) s.text.size s.payload.size
        (wide (Encoding.bit w .t1))) hi) known) m.tag.isLt
      exact ⟨asked i,_,start.trans run⟩
    | false =>
      cases hit : m.feature 51 with
      | true =>
        have same : set1 (bits m) 51 true = bits m := set_same (by simp [bits,hit])
        have run := pick (pick (pick (SemanticsFlagThumb.called (wide m.regs.c) (wide m.regs.z) (wide m.regs.v)
          (wide m.regs.n) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond)
          (wide m.it) (wide m.thumb) (wide m.nrw) (wide m.pending) (asked i) (bits m)
          (wide (Encoding.bit w .t1)) known (record m.tag) (strings s.text.size s.payload.size m.tag)) hi) half) m.regs.el.isLt
        simp only [same,back,panned_blocks] at run
        exact ⟨_,_,pan_writes _,(start.trans run).trans (by
          rw [if_pos (show m.feature Encoding.t1.feature = true from hit)]; rfl)⟩
      | false =>
        have same : set1 (bits m) 51 false = bits m := set_same (by simp [bits,hit])
        have run := pick (pair (pick (pick (undefined (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n)
          (wide m.regs.el) (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond)
          (wide m.it) (wide m.thumb) (wide m.nrw) (wide m.pending) (asked i) (bits m) s.text.size s.payload.size
          (wide (Encoding.bit w .t1))) hi) half) known) m.tag.isLt
        simp only [same] at run
        exact ⟨_,_,fun _ mem => mem,(start.trans run).trans (by
          rw [if_neg (show ¬ m.feature Encoding.t1.feature = true by rw [show Encoding.t1.feature.val = 51 from rfl,hit]; simp)]
          rfl)⟩
end

#print axioms set_same
#print axioms pair
#print axioms pick
#print axioms cfinv_blocks
#print axioms axflag_blocks
#print axioms xaflag_blocks
#print axioms back
#print axioms setpan_words
#print axioms setpan_rest
#print axioms panned_blocks
#print axioms pan_writes
#print axioms a1_blocks
#print axioms first
#print axioms execution
#print axioms in_block
#print axioms framed
#print axioms unframed
#print axioms t1_blocks
end NiuePay.SemanticsFlagBlocks
