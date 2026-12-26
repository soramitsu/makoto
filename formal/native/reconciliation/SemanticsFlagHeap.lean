import SemanticsFlagSimulation
import SemanticsFlagImage
import SemanticsBodies

/-! The state that the decoders read and write, in bytes and as named blocks.

`Shows` states the bytes of the register cells, of the exception record, of
the string that names the place of a throw, of the feature vector, of the
scratch integer and of the string constants. `Linked` states where the linker
and the model start put these objects. `starts` relates every such heap to one
block state. `reads` and `untouched` bring the block state after a run back to
bytes. -/
namespace NiuePay.SemanticsFlagHeap
open SemanticsPending SemanticsFlagMachine SemanticsFlagMemory SemanticsFlagImage
open SemanticsMachine (Word Ty join split fetch put within apart)
open SemanticsFlagSimulation (clear_iff)
open SemanticsBodies (Regs wide words Stored Represents)
set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### Objects -/

/-- The global objects, then three objects that the model start allocates:
the feature values, the exception record and the cell that points to the
string with the place of a throw. -/
def objects : List (String × Nat) :=
  symbols ++ [("feature values",258),("current exception",16),("throw location",8)]

/-- Object, offset and size of each block. The first nine are the register
cells of `SemanticsImage.table`. -/
def cells : List (Nat × Nat × Nat) := table ++ [(17,0,258),(18,0,16),(19,0,8)]

def width (k : Nat) : Nat := ((cells[k]?).map (·.2.2)).getD 0

/-- What the static linker and the model start supply. Objects of 8, 16 and
256 bytes are aligned. Nothing here constrains a value. -/
structure Linked (l : Space) (base : Nat → Nat) : Prop where
  objects : ∀ i s, objects[i]? = some s → ⟨base i,s.2⟩ ∈ l.regions
  disjoint : ∀ i j s t, i ≠ j → SemanticsFlagHeap.objects[i]? = some s → SemanticsFlagHeap.objects[j]? = some t →
    apart ⟨base i,s.2⟩ ⟨base j,t.2⟩
  aligned : ∀ i s, SemanticsFlagHeap.objects[i]? = some s → s.2 % 8 = 0 → base i % 8 = 0
  place : ∀ k e, cells[k]? = some e → l.place k = base e.1 + e.2.1
  dark : ∀ p ∈ l.regions, p.base + p.size < 2^64 ∧ ∀ x, Contains p x → l.arena x = false

theorem same_table : ∀ k < 9, ∀ e ∈ cells[k]?, SemanticsImage.table[k]? = some (e.1,e.2.1,.i64) ∧ e.2.2 = 8 := by
  decide

/-! ### The state of a decoder call -/

/-- The part of the machine that the decoders read or write. `pending` is the
flag `have_exception`. `tag` numbers the constructor of the last exception. -/
structure Machine where
  regs : Regs
  it : BitVec 8
  thumb : BitVec 1
  nrw : BitVec 1
  pending : BitVec 8
  tag : Fin 8
  scratch : Int
  feature : Nat → Bool

/-- Two of the eight exceptions own a string. -/
def Machine.owns (m : Machine) : Bool := m.tag.val == 2 || m.tag.val == 5

/-- The two heap strings that a throw replaces. -/
structure Strings where
  text : Span
  payload : Span

def held (m : Machine) (s : Strings) : List (Nat × Span) :=
  (0,s.text) :: bif m.owns then [(1,s.payload)] else []

def Points (h : Heap) (a p : Nat) : Prop := ∃ bs, fetch h a 8 = some bs ∧ join bs = p

def bit (b : Bool) : Word := bif b then 1 else 0

/-- The bytes of every object that the decoders read. -/
structure Shows (l : Space) (h : Heap) (m : Machine) (s : Strings) : Prop where
  regs : Represents l.toLayout h m.regs
  it : Stored h (l.place 18) 8 (wide m.it)
  thumb : Stored h (l.place 21) 8 (wide m.thumb)
  nrw : Stored h (l.place 22) 8 (wide m.nrw)
  pending : Stored h (l.place 10) 1 (wide m.pending)
  error : Points h (l.place 9) (l.place 26)
  location : Points h (l.place 11) (l.place 27)
  tag : Stored h (l.place 26) 4 (BitVec.ofNat 64 m.tag.val)
  text : Points h (l.place 27) s.text.base
  payload : m.owns = true → Points h (l.place 26 + 8) s.payload.base
  array : Points h (l.place 20 + 8) (l.place 25)
  features : ∀ i, i < 258 → Stored h (l.place 25 + i) 1 (bit (m.feature i))
  scratch : ∃ shape, Mpz l h (l.place 19) m.scratch shape
  literals : ∀ q ∈ texts, ∀ i, i < q.2.length → h (l.place q.1 + i) = some (UInt8.ofNat (q.2.getD i 0))

/-- The two strings are heap objects of their own. -/
structure Owns (l : Space) (m : Machine) (s : Strings) : Prop where
  positive : ∀ q ∈ held m s, 0 < q.2.size
  dark : ∀ q ∈ held m s, q.2.base + q.2.size < 2^64 ∧ ∀ x, Contains q.2 x → l.arena x = false
  away : ∀ q ∈ held m s, ∀ p ∈ l.regions, apart p q.2
  both : m.owns = true → apart s.text s.payload

/-- The allocator's earlier replies, which `free` and `realloc` receive. -/
def Granted (l : Space) (m : Machine) (s : Strings) : Prop := ∀ q ∈ held m s, l.grant q.1 = some q.2.base

/-- The scratch integer has storage for a limb. `mpz_init` alone gives none. -/
def Filled (l : Space) (h : Heap) : Prop := ∃ bs, fetch h (l.place 19) 4 = some bs ∧ 1 ≤ join bs

def slotLimit : Nat := 160
def heapLimit : Nat := 3

def setup (l : Space) (h : Heap) (m : Machine) (s : Strings) : Setup :=
  ⟨l,h,held m s,slotLimit,heapLimit,Filled l h⟩

def entryState (h : Heap) (m : Machine) (s : Strings) : State := ⟨h,[],0,held m s,2⟩

/-! ### The same state as named blocks -/

def eight (w : Word) : List Field := [⟨0,.int .i64,.word w⟩]
def point (r : Ref) : List Field := [⟨0,.ptr,.ref r⟩]
def row (n : Nat) (g : Nat → Word) : List Field := (List.range n).map fun i => ⟨i,.int .i8,.word (g i)⟩
def chars (k : Nat) : List Nat := (texts.lookup k).getD []
def literal (k : Nat) : List Field := row (chars k).length fun i => BitVec.ofNat 64 ((chars k).getD i 0)

def fields (c z v n el el0 pan event cond it thumb nrw pend : Word) (error : List Field) (scratch : Int)
    (f : Nat → Word) (text : Nat) : List (List Field) :=
  [eight c,eight z,eight v,eight n,eight el,eight el0,eight pan,eight event,eight cond,
    point ⟨.glob 26,0⟩,[⟨0,.int .i8,.word pend⟩],point ⟨.glob 27,0⟩,
    literal 12,literal 13,literal 14,literal 15,literal 16,literal 17,
    eight it,[⟨0,.mpz,.big scratch⟩],[⟨8,.ptr,.ref ⟨.glob 25,0⟩⟩],eight thumb,eight nrw,literal 23,literal 24,
    row 258 f,error,point ⟨.obj text,0⟩]

def even (n : Nat) : Nat := if n % 8 = 0 then 8 else 1

def area (written : List Nat) (k : Nat) (fs : List Field) : Area :=
  ⟨width k,even (width k),fs,!written.elem k⟩

/-- Blocks `written` may differ from the entry of the run. -/
def image (c z v n el el0 pan event cond it thumb nrw pend : Word) (error : List Field) (scratch : Int)
    (f : Nat → Word) (text : Nat) (written : List Nat) (slots objs : List (Option Area)) : Blocks where
  glob := (fields c z v n el el0 pan event cond it thumb nrw pend error scratch f text).mapIdx (area written)
  slots := slots
  objs := objs

/-- An exception record with a string, or one whose payload is not read. -/
def record (tag : Nat) : List Field := ⟨0,.int .i32,.word (BitVec.ofNat 64 tag)⟩ ::
  bif tag == 2 || tag == 5 then [⟨8,.ptr,.ref ⟨.obj 1,0⟩⟩] else []

def strings (n0 n1 tag : Nat) : List (Option Area) :=
  [some ⟨n0,1,[],true⟩,bif tag == 2 || tag == 5 then some ⟨n1,1,[],true⟩ else none]

def bits (m : Machine) (i : Nat) : Word := bit (m.feature i)

/-- The image of a state with chosen record, text object, marks and objects. -/
def Machine.blocks (m : Machine) (error : List Field) (text : Nat) (written : List Nat)
    (slots objs : List (Option Area)) : Blocks :=
  image (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
    (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
    (wide m.thumb) (wide m.nrw) (wide m.pending) error m.scratch (bits m) text written slots objs

def initial (m : Machine) (s : Strings) : Blocks :=
  m.blocks (record m.tag) 0 [] [] (strings s.text.size s.payload.size m.tag)

/-! ### Facts about the tables, by evaluation -/

theorem cells_inside : ∀ k < 28, ∃ e s, cells[k]? = some e ∧ objects[e.1]? = some s ∧ e.2.1 + e.2.2 ≤ s.2 ∧
    0 < e.2.2 ∧ (e.2.2 % 8 = 0 → s.2 % 8 = 0 ∧ e.2.1 % 8 = 0) := by
  have all : ∀ k < 28, (match cells[k]? with
      | some e => match objects[e.1]? with
        | some s => decide (e.2.1 + e.2.2 ≤ s.2 ∧ 0 < e.2.2 ∧ (e.2.2 % 8 = 0 → s.2 % 8 = 0 ∧ e.2.1 % 8 = 0))
        | none => false
      | none => false) = true := by decide
  intro k lt
  have ok := all k lt
  split at ok
  · rename_i e he
    split at ok
    · rename_i s hs
      exact ⟨e,s,he,hs,of_decide_eq_true ok⟩
    · cases ok
  · cases ok

theorem cells_apart : ∀ j < 28, ∀ k < 28, j ≠ k → ∀ d ∈ cells[j]?, ∀ e ∈ cells[k]?,
    d.1 ≠ e.1 ∨ d.2.1 + d.2.2 ≤ e.2.1 ∨ e.2.1 + e.2.2 ≤ d.2.1 := by
  have all : ∀ j < 28, ∀ k < 28, (j == k || (match cells[j]?,cells[k]? with
      | some d,some e => decide (d.1 ≠ e.1 ∨ d.2.1 + d.2.2 ≤ e.2.1 ∨ e.2.1 + e.2.2 ≤ d.2.1)
      | _,_ => false)) = true := by decide
  intro j hj k hk ne d hd e he
  have ok := all j hj k hk
  rw [Option.mem_def.mp hd,Option.mem_def.mp he,beq_eq_false_iff_ne.mpr ne] at ok
  exact of_decide_eq_true ok

theorem chars_small : ∀ k < 28, ∀ i < (chars k).length, (chars k).getD i 0 < 256 := by decide

theorem chars_width : ∀ k ∈ [12,13,14,15,16,17,23,24], (chars k).length = width k ∧ (k,chars k) ∈ texts := by decide

theorem fields_length (c z v n el el0 pan event cond it thumb nrw pend : Word) (error : List Field) (scratch : Int)
    (f : Nat → Word) (text : Nat) :
    (fields c z v n el el0 pan event cond it thumb nrw pend error scratch f text).length = 28 := rfl

/-! ### Blocks of an image -/

/-- What the fields of one block must satisfy, wherever they are. -/
def Inner (size : Nat) (fs : List Field) : Prop :=
  (∀ f ∈ fs, f.off + f.kind.size ≤ size) ∧ fs.Pairwise fun f g => f.clear g.off g.kind.size

theorem row_inner (n : Nat) (g : Nat → Word) : Inner n (row n g) := by
  constructor
  · intro f mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have := List.mem_range.mp hi
    change i + 1 ≤ n
    omega
  · unfold row
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} lt => ?_
    rw [clear_iff]
    exact .inl (show i + 1 ≤ j by omega)

theorem one_inner {size : Nat} {f : Field} (fit : f.off + f.kind.size ≤ size) : Inner size [f] :=
  ⟨by simpa using fit,List.pairwise_singleton _ _⟩

theorem at_glob {c z v n el el0 pan event cond it thumb nrw pend : Word} {error : List Field} {scratch : Int}
    {f : Nat → Word} {text : Nat} {written : List Nat} {slots objs : List (Option Area)} {k : Nat} {b : Area}
    (hit : (image c z v n el el0 pan event cond it thumb nrw pend error scratch f text written slots objs).at
      (.glob k) = some b) :
    k < 28 ∧ ∃ fs, (fields c z v n el el0 pan event cond it thumb nrw pend error scratch f text)[k]? = some fs ∧
      b = area written k fs := by
  simp only [Blocks.at,image,List.getElem?_mapIdx,Option.map_eq_some_iff] at hit
  obtain ⟨fs,got,eq⟩ := hit
  exact ⟨(List.getElem?_eq_some_iff.mp got).1,fs,got,eq.symm⟩

theorem fields_inner {c z v n el el0 pan event cond it thumb nrw pend : Word} {error : List Field} {scratch : Int}
    {f : Nat → Word} {text : Nat} (record : Inner 16 error) {k : Nat} {fs : List Field}
    (got : (fields c z v n el el0 pan event cond it thumb nrw pend error scratch f text)[k]? = some fs) :
    Inner (width k) fs := by
  have lit : ∀ k ∈ [12,13,14,15,16,17,23,24], Inner (width k) (literal k) := by
    intro k mem
    rw [← (chars_width k mem).1]
    exact row_inner _ _
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 18 | 19 | 20 | 21 | 22 | 27 =>
    cases Option.some.inj got
    exact one_inner (Nat.le_of_ble_eq_true rfl)
  | 12 | 13 | 14 | 15 | 16 | 17 | 23 | 24 =>
    cases Option.some.inj got
    exact lit _ (by decide)
  | 25 => cases Option.some.inj got; exact row_inner 258 f
  | 26 => cases Option.some.inj got; exact record
  | k+28 => simp [fields] at got

theorem row_plain {n : Nat} {g : Nat → Word} {f : Field} (mem : f ∈ row n g) : f.kind ≠ .mpz := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp

/-- The scratch integer is the only integer of GMP. -/
theorem fields_numbers {c z v n el el0 pan event cond it thumb nrw pend : Word} {error : List Field} {scratch : Int}
    {g : Nat → Word} {text : Nat} (record : ∀ f ∈ error, f.kind ≠ .mpz) {k : Nat} {fs : List Field}
    (got : (fields c z v n el el0 pan event cond it thumb nrw pend error scratch g text)[k]? = some fs)
    {f : Field} (mem : f ∈ fs) (big : f.kind = .mpz) : k = 19 ∧ f = ⟨0,.mpz,.big scratch⟩ := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 18 | 20 | 21 | 22 | 27 =>
    cases Option.some.inj got
    cases List.mem_singleton.mp mem
    cases big
  | 12 | 13 | 14 | 15 | 16 | 17 | 23 | 24 | 25 =>
    cases Option.some.inj got
    exact absurd big (row_plain mem)
  | 19 =>
    cases Option.some.inj got
    exact ⟨rfl,List.mem_singleton.mp mem⟩
  | 26 => cases Option.some.inj got; exact absurd big (record f mem)
  | k+28 => simp [fields] at got

/-! ### Addresses -/

theorem width_eq {k : Nat} {e : Nat × Nat × Nat} (he : cells[k]? = some e) : width k = e.2.2 := by
  simp [width,he]

section
variable {l : Space} {base : Nat → Nat} (link : Linked l base)
include link

theorem glob_home {k : Nat} (lt : k < 28) : ∃ i s, objects[i]? = some s ∧ base i ≤ l.place k ∧
    l.place k + width k ≤ base i + s.2 ∧ (width k % 8 = 0 → l.place k % 8 = 0) ∧ 0 < width k := by
  obtain ⟨e,s,he,hs,inside,pos,div⟩ := cells_inside k lt
  rw [width_eq he,link.place k e he]
  refine ⟨e.1,s,hs,by omega,by omega,fun h => ?_,pos⟩
  have := link.aligned e.1 s hs (div h).1
  have := (div h).2
  omega

theorem glob_apart {j k : Nat} (hj : j < 28) (hk : k < 28) (ne : j ≠ k) :
    apart ⟨l.place j,width j⟩ ⟨l.place k,width k⟩ := by
  obtain ⟨d,s,hd,hs,in1,_⟩ := cells_inside j hj
  obtain ⟨e,t,he,ht,in2,_⟩ := cells_inside k hk
  rw [width_eq hd,width_eq he,link.place j d hd,link.place k e he]
  by_cases same : d.1 = e.1
  · rcases cells_apart j hj k hk ne d hd e he with no | sep
    · exact absurd same no
    · simp only [apart,Bool.or_eq_true,decide_eq_true_eq,same]
      omega
  · have sep := link.disjoint _ _ s t same hs ht
    simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep ⊢
    omega
end

theorem held_id {m : Machine} {s : Strings} {q r : Nat × Span} (hq : q ∈ held m s) (hr : r ∈ held m s)
    (eq : q.1 = r.1) : q = r := by
  unfold held at hq hr
  cases h : m.owns <;> simp [h] at hq hr
  · rw [hq,hr]
  · rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> first | rfl | cases eq

theorem obj_at {m : Machine} {s : Strings} {n : Nat} {b : Area} (hit : (initial m s).at (.obj n) = some b) :
    ∃ q ∈ held m s, q.1 = n ∧ b = ⟨q.2.size,1,[],true⟩ := by
  change ((strings s.text.size s.payload.size m.tag)[n]?).join = some b at hit
  unfold strings at hit
  match n with
  | 0 => cases hit; exact ⟨(0,s.text),by simp [held],rfl,rfl⟩
  | 1 =>
    change (bif m.owns then _ else _) = some b at hit
    cases h : m.owns with
    | false => rw [h] at hit; cases hit
    | true => rw [h] at hit; cases hit; exact ⟨(1,s.payload),by simp [held,h],rfl,rfl⟩
  | n+2 => simp at hit

theorem held_at {m : Machine} {s : Strings} {q : Nat × Span} (mem : q ∈ held m s) :
    (initial m s).at (.obj q.1) = some ⟨q.2.size,1,[],true⟩ := by
  change ((strings s.text.size s.payload.size m.tag)[q.1]?).join = _
  unfold held at mem
  cases h : m.owns with
  | false => rw [h] at mem; simp at mem; subst mem; rfl
  | true =>
    rw [h] at mem
    simp at mem
    rcases mem with rfl | rfl
    · rfl
    · change (bif m.owns then _ else _) = _
      rw [h]
      rfl

theorem no_slot (m : Machine) (s : Strings) (n : Nat) : (initial m s).at (.slot n) = none := by
  simp [initial,Machine.blocks,image,Blocks.at]

/-! ### Bytes and fields -/

theorem byte_stored {h : Heap} {a x : Nat} (small : x < 256) :
    h a = some (UInt8.ofNat x) ↔ Stored h a 1 (BitVec.ofNat 64 x) := by
  have back : (UInt8.ofNat x).toNat = x := by simp [UInt8.toNat_ofNat',Nat.mod_eq_of_lt small]
  constructor
  · intro got
    exact ⟨[UInt8.ofNat x],by simp [fetch,got],by simp [join,back]⟩
  · rintro ⟨bs,got,eq⟩
    cases here : h a with
    | none => simp [fetch,here] at got
    | some b =>
      simp only [fetch,here,Option.some.injEq] at got
      subst got
      have := congrArg BitVec.toNat eq
      have lt := b.toNat_lt
      simp only [join,Nat.mul_zero,Nat.add_zero,BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      rw [← UInt8.toNat_inj.mp (this.trans back.symm)]

theorem word_shown {l : Space} {h : Heap} {a : Nat} {t : Ty} {v : Word} (ne : t ≠ .i1) :
    Shown l h a (.int t) (.word v) ↔ Stored h a t.size v :=
  ⟨fun ⟨bs,got,eq,_⟩ => ⟨bs,got,eq⟩,fun ⟨bs,got,eq⟩ => ⟨bs,got,eq,fun one => absurd one ne⟩⟩

theorem point_shown {l : Space} {h : Heap} {a b : Nat} {p : Place} (at_ : address l p = some b) :
    Shown l h a .ptr (.ref ⟨p,0⟩) ↔ Points h a b := by
  constructor
  · rintro ⟨x,bs,here,got,eq⟩
    cases Option.some.inj (at_.symm.trans here)
    exact ⟨bs,got,eq⟩
  · rintro ⟨bs,got,eq⟩
    exact ⟨b,bs,at_,got,eq⟩

theorem row_shown {l : Space} {h : Heap} {a n : Nat} {g : Nat → Word} :
    (∀ f ∈ row n g, Shown l h (a + f.off) f.kind f.value) ↔ ∀ i, i < n → Stored h (a+i) 1 (g i) := by
  constructor
  · intro all i lt
    exact (word_shown (by simp)).mp (all ⟨i,.int .i8,.word (g i)⟩ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))
  · intro all f mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact (word_shown (by simp)).mpr (all i (List.mem_range.mp hi))

theorem literal_shown {l : Space} {h : Heap} {k : Nat} (small : k < 28) :
    (∀ f ∈ literal k, Shown l h (l.place k + f.off) f.kind f.value) ↔
      ∀ i, i < (chars k).length → h (l.place k + i) = some (UInt8.ofNat ((chars k).getD i 0)) := by
  unfold literal
  rw [row_shown]
  exact forall_congr' fun i => forall_congr' fun lt => (byte_stored (chars_small k small i lt)).symm

theorem texts_all : ∀ q ∈ texts, q.1 ∈ [12,13,14,15,16,17,23,24] ∧ q.2 = chars q.1 := by decide

/-- The nine register cells in the order of the image. -/
theorem represents_iff {l : Space} {h : Heap} {r : Regs} :
    Represents l.toLayout h r ↔ ∀ k, k < 9 → ∀ x ∈ (words r)[k]?, Stored h (l.place k) 8 x := by
  constructor
  · intro rep k lt x hx
    have len : k < cells.length := by simp only [cells,table,List.length_append,List.length_cons,List.length_nil]; omega
    obtain ⟨he,_⟩ := same_table k lt _ (List.getElem?_eq_getElem len)
    exact rep k _ x he hx
  · intro all k e x he hx
    have lt : k < 9 := (List.getElem?_eq_some_iff.mp hx).1
    have size := SemanticsBodies.table_eight k e he
    rw [size]
    exact all k lt x hx

theorem initial_holds {l : Space} {h : Heap} {m : Machine} {s : Strings} (shows : Shows l h m s)
    (grants : Granted l m s) {k : Nat} {fs : List Field}
    (got : (fields (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) (record m.tag) m.scratch (bits m) 0)[k]? = some fs) :
    ∀ f ∈ fs, Shown l h (l.place k + f.off) f.kind f.value := by
  have regs := represents_iff.mp shows.regs
  have lit : ∀ k ∈ [12,13,14,15,16,17,23,24], ∀ f ∈ literal k, Shown l h (l.place k + f.off) f.kind f.value := by
    intro k mem
    have lt : k < 28 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    exact (literal_shown lt).mpr (shows.literals (k,chars k) (chars_width k mem).2)
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (word_shown (by simp)).mpr (regs _ (by omega) _ rfl)
  | 9 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (point_shown rfl).mpr shows.error
  | 10 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (word_shown (by simp)).mpr shows.pending
  | 11 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (point_shown rfl).mpr shows.location
  | 12 | 13 | 14 | 15 | 16 | 17 | 23 | 24 => cases Option.some.inj got; exact lit _ (by decide)
  | 18 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (word_shown (by simp)).mpr shows.it
  | 19 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    trivial
  | 20 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (point_shown rfl).mpr shows.array
  | 21 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (word_shown (by simp)).mpr shows.thumb
  | 22 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (word_shown (by simp)).mpr shows.nrw
  | 25 => cases Option.some.inj got; exact row_shown.mpr shows.features
  | 26 =>
    cases Option.some.inj got
    intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (word_shown (by simp)).mpr shows.tag
    · change f ∈ (bif m.owns then _ else _) at mem
      cases own : m.owns with
      | false => rw [own] at mem; cases mem
      | true =>
        rw [own] at mem
        cases List.mem_singleton.mp mem
        exact (point_shown (p := .obj 1) (grants (1,s.payload) (by simp [held,own]))).mpr (shows.payload own)
  | 27 =>
    cases Option.some.inj got
    intro f mem
    cases List.mem_singleton.mp mem
    exact (point_shown (p := .obj 0) (grants (0,s.text) (by simp [held]))).mpr shows.text
  | k+28 => simp [fields] at got

theorem record_inner (tag : Nat) : Inner 16 (record tag) := by
  unfold record
  cases tag == 2 || tag == 5 with
  | false => exact one_inner (Nat.le_of_ble_eq_true rfl)
  | true =>
    refine ⟨by
      intro f mem
      simp at mem
      rcases mem with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl,?_⟩
    simp only [cond_true,List.pairwise_cons,List.mem_singleton,List.not_mem_nil,false_implies,implies_true,
      List.Pairwise.nil,and_true]
    rintro _ rfl
    rfl

theorem record_plain (tag : Nat) : ∀ f ∈ record tag, f.kind ≠ .mpz := by
  intro f mem
  unfold record at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp
  · cases h : tag == 2 || tag == 5 with
    | false => rw [h] at mem; cases mem
    | true => rw [h] at mem; cases List.mem_singleton.mp mem; simp

/-! ### The entry of a run -/

theorem live_scratch {l : Space} {c z v n el el0 pan event cond it thumb nrw pend : Word} {error : List Field}
    {scratch : Int} {g : Nat → Word} {text : Nat} {written : List Nat} {slots objs : List (Option Area)}
    (record : ∀ f ∈ error, f.kind ≠ .mpz)
    (plain : ∀ p b, (∀ i, p ≠ .glob i) →
      (image c z v n el el0 pan event cond it thumb nrw pend error scratch g text written slots objs).at p = some b →
      ∀ f ∈ b.fields, f.kind ≠ .mpz) {a : Nat}
    (live : Live l (image c z v n el el0 pan event cond it thumb nrw pend error scratch g text written slots objs) a) :
    a = l.place 19 := by
  obtain ⟨p,b,f,x,hit,mem,big,at_,rfl⟩ := live
  cases p with
  | glob k =>
    obtain ⟨_,fs,got,rfl⟩ := at_glob hit
    obtain ⟨rfl,rfl⟩ := fields_numbers record got mem big
    cases Option.some.inj at_
    rfl
  | slot n => exact absurd big (plain _ _ (by simp) hit f mem)
  | obj n => exact absurd big (plain _ _ (by simp) hit f mem)

/-- Every state that the premises describe is a state of named blocks. -/
theorem starts {l : Space} {base : Nat → Nat} (link : Linked l base) {h : Heap} {m : Machine} {s : Strings}
    (shows : Shows l h m s) (owns : Owns l m s) (grants : Granted l m s) :
    Sim (setup l h m s) (initial m s) (entryState h m s) := by
  have noslot : ∀ {n b}, (initial m s).at (.slot n) = some b → False := by
    intro n b hit
    rw [no_slot] at hit
    cases hit
  have home : ∀ {k b}, (initial m s).at (.glob k) = some b → k < 28 ∧ b.size = width k ∧ b.align = even (width k) := by
    intro k b hit
    obtain ⟨lt,fs,_,rfl⟩ := at_glob hit
    exact ⟨lt,rfl,rfl⟩
  have region : ∀ {k}, k < 28 → ∃ p ∈ l.regions, within p (l.place k) (width k) := by
    intro k lt
    obtain ⟨i,o,ho,lo,hi,_⟩ := glob_home link lt
    refine ⟨_,link.objects i o ho,?_⟩
    simp only [within,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have outer : ∀ {k q}, k < 28 → q ∈ held m s → apart ⟨l.place k,width k⟩ q.2 := by
    intro k q lt mem
    obtain ⟨p,hp,inside⟩ := region lt
    have sep := owns.away q mem p hp
    simp only [apart,within,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at sep inside ⊢
    omega
  have plain : ∀ p b, (∀ i, p ≠ .glob i) → (initial m s).at p = some b → ∀ f ∈ b.fields, f.kind ≠ .mpz := by
    intro p b ne hit f mem
    cases p with
    | glob i => exact absurd rfl (ne i)
    | slot n => exact (noslot hit).elim
    | obj n =>
      obtain ⟨q,_,_,rfl⟩ := obj_at hit
      cases mem
  refine {
    count := rfl, short := Nat.zero_le _, asks := rfl, grown := ?_
    slots := fun n b hit => (noslot hit).elim, objs := ?_, born := (fun _ mem => nomatch mem), made := ?_
    positive := owns.positive, placed := (fun _ mem => nomatch mem), granted := fun q mem => .inl mem
    away := ?_, clear := ?_, aligned := ?_, globals := ?_, separate := ?_, inside := ?_, holds := ?_, numbers := ?_
    frame := fun _ _ _ => rfl, kept := fun _ _ _ _ _ _ _ _ => rfl }
  · change (held m s).length ≤ 2 ∧ 2 ≤ max (held m s).length 3
    unfold held
    cases m.owns <;> simp
  · intro n b hit
    obtain ⟨q,mem,rfl,rfl⟩ := obj_at hit
    exact ⟨q.2.base,grants q mem,mem⟩
  · intro q mem
    exact ⟨_,held_at mem,grants q mem,rfl⟩
  · intro q mem p hp
    exact owns.away q (by simpa [entryState] using mem) p hp
  · intro p mem
    simp only [spans,entryState,setup,List.map_nil,List.append_nil,List.mem_append,List.mem_map] at mem
    rcases mem with mem | ⟨q,mem,rfl⟩
    · exact link.dark p mem
    · exact owns.dark q mem
  · intro p b a hit at_
    cases p with
    | glob k =>
      obtain ⟨lt,_,eq⟩ := home hit
      cases Option.some.inj at_
      obtain ⟨_,_,_,_,_,div,_⟩ := glob_home link lt
      rw [eq,even]
      split
      · rename_i h; exact div h
      · exact Nat.mod_one _
    | slot n => exact (noslot hit).elim
    | obj n =>
      obtain ⟨q,_,_,rfl⟩ := obj_at hit
      exact Nat.mod_one _
  · intro k b hit
    obtain ⟨lt,eq,_⟩ := home hit
    rw [eq]
    exact region lt
  · intro p q b d x y ne hb hd hx hy
    cases p with
    | slot n => exact (noslot hb).elim
    | glob j =>
      obtain ⟨lj,ej,_⟩ := home hb
      cases Option.some.inj hx
      rw [ej]
      cases q with
      | slot n => exact (noslot hd).elim
      | glob k =>
        obtain ⟨lk,ek,_⟩ := home hd
        cases Option.some.inj hy
        rw [ek]
        exact glob_apart link lj lk (fun eq => ne (congrArg Place.glob eq))
      | obj n =>
        obtain ⟨r,mem,rfl,rfl⟩ := obj_at hd
        cases Option.some.inj ((grants r mem).symm.trans hy)
        exact outer lj mem
    | obj n =>
      obtain ⟨r,mem,rfl,rfl⟩ := obj_at hb
      cases Option.some.inj ((grants r mem).symm.trans hx)
      cases q with
      | slot n => exact (noslot hd).elim
      | glob k =>
        obtain ⟨lk,ek,_⟩ := home hd
        cases Option.some.inj hy
        rw [ek]
        exact SemanticsMachine.apart_symm (outer lk mem)
      | obj n =>
        obtain ⟨u,mem',rfl,rfl⟩ := obj_at hd
        cases Option.some.inj ((grants u mem').symm.trans hy)
        unfold held at mem mem'
        cases own : m.owns with
        | false =>
          simp [own] at mem mem'
          subst mem mem'
          exact absurd rfl ne
        | true =>
          simp [own] at mem mem'
          rcases mem with rfl | rfl <;> rcases mem' with rfl | rfl
          · exact absurd rfl ne
          · exact owns.both own
          · exact SemanticsMachine.apart_symm (owns.both own)
          · exact absurd rfl ne
  · intro p b hit
    cases p with
    | glob k =>
      obtain ⟨_,fs,got,rfl⟩ := at_glob hit
      exact fields_inner (record_inner _) got
    | slot n => exact (noslot hit).elim
    | obj n =>
      obtain ⟨q,_,_,rfl⟩ := obj_at hit
      exact ⟨(fun _ mem => nomatch mem),List.Pairwise.nil⟩
  · intro p b a hit at_
    cases p with
    | glob k =>
      obtain ⟨_,fs,got,rfl⟩ := at_glob hit
      cases Option.some.inj at_
      exact initial_holds shows grants got
    | slot n => exact (noslot hit).elim
    | obj n =>
      obtain ⟨q,_,_,rfl⟩ := obj_at hit
      exact fun _ mem => nomatch mem
  · obtain ⟨shape,number⟩ := shows.scratch
    refine ⟨fun _ => m.scratch,?_,fun _ => shape,?_,?_⟩
    · intro p b a hit at_ f mem big
      cases p with
      | glob k =>
        obtain ⟨_,fs,got,rfl⟩ := at_glob hit
        obtain ⟨_,rfl⟩ := fields_numbers (record_plain _) got mem big
        rfl
      | slot n => exact (noslot hit).elim
      | obj n => exact absurd big (plain _ _ (by simp) hit f mem)
    · intro a live
      cases live_scratch (record_plain _) plain live
      refine ⟨number,fun x seen => ?_,fun room => ?_⟩
      · obtain ⟨p,hp,inside⟩ := region (k := 19) (by omega)
        refine (link.dark p hp).2 x ?_
        have sixteen : width 19 = 16 := by decide
        rw [sixteen] at inside
        simp only [within,Bool.and_eq_true,decide_eq_true_eq] at inside
        change l.place 19 ≤ x ∧ x < l.place 19 + 16 at seen
        simp only [Contains]
        omega
      · obtain ⟨bs,got,one⟩ := room.1
        obtain ⟨cs,got',eq⟩ := number.alloc
        cases Option.some.inj (got.symm.trans got')
        exact eq ▸ one
    · intro a b la lb ne
      exact absurd ((live_scratch (record_plain _) plain la).trans (live_scratch (record_plain _) plain lb).symm) ne

/-! ### The end of a run -/

section
variable {w : Setup} {m : Machine} {error : List Field} {text : Nat} {written : List Nat}
  {slots objs : List (Option Area)} {t : State}

theorem block_at (k : Nat) (fs : List Field)
    (got : (fields (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) error m.scratch (bits m) text)[k]? = some fs) :
    (m.blocks error text written slots objs).at (.glob k) = some (area written k fs) := by
  simp only [Blocks.at,Machine.blocks,image,List.getElem?_mapIdx,got,Option.map_some]

/-- The bytes at the end of a run show the state of the final blocks. -/
theorem reads (sim : Sim w (m.blocks error text written slots objs) t) {s : Strings}
    (tag : (⟨0,.int .i32,.word (BitVec.ofNat 64 m.tag.val)⟩ : Field) ∈ error)
    (place : w.l.grant text = some s.text.base)
    (payload : m.owns = true → ∃ n, (⟨8,.ptr,.ref ⟨.obj n,0⟩⟩ : Field) ∈ error ∧ w.l.grant n = some s.payload.base) :
    Shows w.l t.heap m s := by
  have holds : ∀ k fs, (fields (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) error m.scratch (bits m) text)[k]? = some fs →
      ∀ f ∈ fs, Shown w.l t.heap (w.l.place k + f.off) f.kind f.value :=
    fun k fs got f mem => sim.holds (.glob k) _ _ (block_at k fs got) rfl f mem
  have one : ∀ k f, (fields (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) error m.scratch (bits m) text)[k]? = some [f] →
      Shown w.l t.heap (w.l.place k + f.off) f.kind f.value :=
    fun k f got => holds k _ got f (List.mem_singleton.mpr rfl)
  have word : ∀ k v, (fields (wide m.regs.c) (wide m.regs.z) (wide m.regs.v) (wide m.regs.n) (wide m.regs.el)
      (wide SemanticsBodies.Sail.EL0) (wide m.regs.pan) (wide m.regs.event) (wide m.regs.cond) (wide m.it)
      (wide m.thumb) (wide m.nrw) (wide m.pending) error m.scratch (bits m) text)[k]? = some (eight v) →
      Stored t.heap (w.l.place k) 8 v :=
    fun k v got => (word_shown (by simp)).mp (one k _ got)
  exact {
    regs := by
      refine represents_iff.mpr fun k lt x hx => ?_
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases Option.some.inj hx; exact word _ _ rfl
      | k+9 => omega
    it := word 18 _ rfl
    thumb := word 21 _ rfl
    nrw := word 22 _ rfl
    pending := (word_shown (by simp)).mp (one 10 _ rfl)
    error := (point_shown rfl).mp (one 9 _ rfl)
    location := (point_shown rfl).mp (one 11 _ rfl)
    tag := (word_shown (by simp)).mp (holds 26 error rfl _ tag)
    text := (point_shown (p := .obj text) place).mp (one 27 _ rfl)
    payload := fun own => by
      obtain ⟨n,mem,at_⟩ := payload own
      exact (point_shown (p := .obj n) at_).mp (holds 26 error rfl _ mem)
    array := (point_shown rfl).mp (one 20 _ rfl)
    features := row_shown.mp (holds 25 _ rfl)
    scratch := by
      obtain ⟨value,named,shape,each,_⟩ := sim.numbers
      have hit := block_at (m := m) (error := error) (text := text) (written := written) (slots := slots)
        (objs := objs) 19 _ rfl
      have live : Live w.l (m.blocks error text written slots objs) (w.l.place 19) :=
        ⟨_,_,⟨0,.mpz,.big m.scratch⟩,_,hit,List.mem_singleton.mpr rfl,rfl,rfl,rfl⟩
      have eq : m.scratch = value (w.l.place 19) :=
        Datum.big.inj (named _ _ _ hit rfl _ (List.mem_singleton.mpr rfl) rfl)
      have number := (each _ live).1
      rw [← eq] at number
      exact ⟨_,number⟩
    literals := by
      intro q mem
      obtain ⟨which,eq⟩ := texts_all q mem
      have all : ∀ k ∈ [12,13,14,15,16,17,23,24], ∀ f ∈ literal k,
          Shown w.l t.heap (w.l.place k + f.off) f.kind f.value := by
        intro k mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact holds _ _ rfl
      have lt : q.1 < 28 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which
        omega
      have := (literal_shown lt).mp (all q.1 which)
      rw [eq]
      exact this }

/-- Bytes of the process regions outside the written blocks are unchanged. -/
theorem untouched (sim : Sim w (m.blocks error text written slots objs) t) {x : Nat}
    (live : ∃ p ∈ w.l.regions, Contains p x)
    (out : ∀ k ∈ written, ¬ Contains ⟨w.l.place k,width k⟩ x) : t.heap x = w.start x := by
  by_cases inside : ∃ k b, (m.blocks error text written slots objs).at (.glob k) = some b ∧
      Contains ⟨w.l.place k,b.size⟩ x
  · obtain ⟨k,b,hit,seen⟩ := inside
    obtain ⟨_,fs,_,rfl⟩ := at_glob hit
    refine sim.kept _ _ _ hit rfl ?_ x seen
    cases mark : written.elem k with
    | false => change (!written.elem k) = true; rw [mark]; rfl
    | true => exact absurd seen (out k (List.elem_iff.mp mark))
  · exact sim.frame x live fun k b hit seen => inside ⟨k,b,hit,seen⟩
end

#print axioms same_table
#print axioms cells_inside
#print axioms cells_apart
#print axioms chars_small
#print axioms chars_width
#print axioms fields_length
#print axioms row_inner
#print axioms one_inner
#print axioms at_glob
#print axioms fields_inner
#print axioms row_plain
#print axioms fields_numbers
#print axioms width_eq
#print axioms glob_home
#print axioms glob_apart
#print axioms held_id
#print axioms obj_at
#print axioms held_at
#print axioms no_slot
#print axioms byte_stored
#print axioms word_shown
#print axioms point_shown
#print axioms row_shown
#print axioms literal_shown
#print axioms texts_all
#print axioms represents_iff
#print axioms initial_holds
#print axioms record_inner
#print axioms record_plain
#print axioms live_scratch
#print axioms starts
#print axioms block_at
#print axioms reads
#print axioms untouched
end NiuePay.SemanticsFlagHeap
