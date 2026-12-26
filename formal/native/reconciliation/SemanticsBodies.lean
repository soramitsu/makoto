import SemanticsImage
import TrajectoryRefl

/-! Total correctness of five complete instruction bodies, read from the
pinned LLVM text, for every register value, prior heap, link address and
stack placement. The Sail side is a transcription of the pinned clauses. The
packet compares that text with the model source. The trusted steps are the
LLVM reader, this LLVM semantics, the transcription and LLVM's backend. -/
namespace NiuePay.SemanticsBodies
open SemanticsPending SemanticsMachine SemanticsImage
set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### From a linked image to the typed cells -/

def read (h : Heap) (a n : Nat) : Word := BitVec.ofNat 64 (join ((fetch h a n).getD []))

/-- Initialized bytes with a given little-endian value. -/
def Stored (h : Heap) (a n : Nat) (x : Word) : Prop :=
  ∃ bs, fetch h a n = some bs ∧ BitVec.ofNat 64 (join bs) = x

theorem Stored.eq {h : Heap} {a n : Nat} {x : Word} (s : Stored h a n x) : read h a n = x := by
  obtain ⟨bs,got,value⟩ := s
  rw [read,got,Option.getD_some,value]

/-- What the static linker supplies. Nothing here constrains a value. -/
structure Linked (l : Layout) (base : Nat → Nat) : Prop where
  objects : ∀ i s, symbols[i]? = some s → ⟨base i,s.2⟩ ∈ l.regions
  disjoint : ∀ i j s t, i ≠ j → symbols[i]? = some s → symbols[j]? = some t →
    apart ⟨base i,s.2⟩ ⟨base j,t.2⟩
  aligned : ∀ i, i < symbols.length → base i % 8 = 0
  place : ∀ k e, table[k]? = some e → l.place k = base e.1 + e.2.1

/-- Every global byte is initialized. C gives static objects a value. -/
def Mapped (l : Layout) (h : Heap) :=
  ∀ k e, table[k]? = some e → ∃ bs, fetch h (l.place k) e.2.2.size = some bs

def initial (l : Layout) (h : Heap) : Cells :=
  ⟨table.mapIdx (fun k e => ⟨e.2.2,some (read h (l.place k) e.2.2.size)⟩),[]⟩

def fits (a b : Nat × Nat × Ty) : Bool :=
  a.1 != b.1 || a.2.1 + a.2.2.size ≤ b.2.1 || b.2.1 + b.2.2.size ≤ a.2.1

def contained (e : Nat × Nat × Ty) : Bool :=
  match symbols[e.1]? with
  | some s => decide (e.2.1 + e.2.2.size ≤ s.2 ∧ e.2.1 % 8 = 0 ∧ e.2.2 ≠ .i1)
  | none => false

theorem table_inside (k : Nat) (e : Nat × Nat × Ty) (he : table[k]? = some e) :
    ∃ s : String × Nat, symbols[e.1]? = some s ∧ e.2.1 + e.2.2.size ≤ s.2 ∧
      e.2.1 % 8 = 0 ∧ e.2.2 ≠ .i1 := by
  have all : ∀ e ∈ table, contained e = true := by decide
  have ok := all e (List.mem_of_getElem? he)
  unfold contained at ok
  split at ok
  · rename_i s hs
    exact ⟨s,hs,of_decide_eq_true ok⟩
  · cases ok

theorem table_apart (j k : Nat) (d e : Nat × Nat × Ty) (ne : j ≠ k)
    (hd : table[j]? = some d) (he : table[k]? = some e) : fits d e = true := by
  have all : ∀ j ∈ List.range table.length, ∀ k ∈ List.range table.length, j ≠ k →
      ∀ d ∈ table[j]?, ∀ e ∈ table[k]?, fits d e = true := by decide
  exact all j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hd).1)
    k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp he).1) ne d hd e he

theorem initial_at {l : Layout} {h : Heap} {p : Loc} {x : Cell} (hit : (initial l h).at p = some x) :
    ∃ k e, p = .glob k ∧ table[k]? = some e ∧
      x = ⟨e.2.2,some (read h (l.place k) e.2.2.size)⟩ := by
  cases p with
  | slot n => simp [Cells.at,initial] at hit
  | glob k =>
    simp only [Cells.at,initial,List.getElem?_mapIdx,Option.map_eq_some_iff] at hit
    obtain ⟨e,he,eq⟩ := hit
    exact ⟨k,e,rfl,he,eq.symm⟩

theorem size_divides (t : Ty) {x : Nat} (h : x % 8 = 0) : x % t.size = 0 := by
  cases t <;> simp only [Ty.size] <;> omega

theorem start {l : Layout} {base : Nat → Nat} (link : Linked l base) {h : Heap}
    (mapped : Mapped l h) : Sim l h (initial l h) ⟨h,[],0⟩ := by
  refine {
    count := rfl
    born := fun _ mem => nomatch mem
    stack := fun _ mem => nomatch mem
    placed := fun _ mem => nomatch mem
    frame := fun _ _ _ => rfl
    slots := ?_, aligned := ?_, globals := ?_, separate := ?_, holds := ?_ }
  · intro n x hit
    obtain ⟨k,e,eq,_⟩ := initial_at hit
    cases eq
  · intro p x a hit at_
    obtain ⟨k,e,rfl,he,rfl⟩ := initial_at hit
    cases Option.some.inj at_
    obtain ⟨s,hs,_,even,_⟩ := table_inside k e he
    have := link.aligned e.1 (List.getElem?_eq_some_iff.mp hs).1
    apply size_divides
    rw [link.place k e he]
    omega
  · intro i x hit
    obtain ⟨k,e,eq,he,rfl⟩ := initial_at hit
    cases eq
    obtain ⟨s,hs,inside,_⟩ := table_inside i e he
    refine ⟨_,link.objects _ s hs,?_⟩
    rw [link.place i e he]
    simp only [within,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · intro p q x y a b ne hx hy ha hb
    obtain ⟨j,d,rfl,hd,rfl⟩ := initial_at hx
    obtain ⟨k,e,rfl,he,rfl⟩ := initial_at hy
    cases Option.some.inj ha
    cases Option.some.inj hb
    have ok := table_apart j k d e (fun eq => ne (congrArg Loc.glob eq)) hd he
    obtain ⟨s,hs,in1,_⟩ := table_inside j d hd
    obtain ⟨t,ht,in2,_⟩ := table_inside k e he
    rw [link.place j d hd,link.place k e he]
    by_cases same : d.1 = e.1
    · simp only [fits,same,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at ok
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq,same]
      omega
    · have sep := link.disjoint _ _ s t same hs ht
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep ⊢
      omega
  · intro p x a hit at_
    obtain ⟨k,e,rfl,he,rfl⟩ := initial_at hit
    cases Option.some.inj at_
    intro v hv
    cases Option.some.inj hv
    obtain ⟨bs,got⟩ := mapped k e he
    obtain ⟨_,_,_,_,ne⟩ := table_inside k e he
    exact ⟨bs,got,by simp only [read,got,Option.getD_some],fun bit => absurd bit ne⟩

theorem join_lt (bs : List UInt8) : join bs < 256^bs.length := by
  induction bs with
  | nil => simp [join]
  | cons b bs ih =>
    have := b.toNat_lt
    simp only [join,List.length_cons,Nat.pow_succ]
    omega

theorem join_inj {bs cs : List UInt8} (len : bs.length = cs.length) (eq : join bs = join cs) : bs = cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all
  | cons b bs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      simp only [join] at eq
      have h1 : b.toNat = c.toNat := by omega
      have h2 : join bs = join cs := by omega
      rw [UInt8.toNat_inj.mp h1,ih (by simpa using len) h2]

theorem fetch_length {h : Heap} {a n : Nat} {bs : List UInt8} (got : fetch h a n = some bs) :
    bs.length = n := by
  induction n generalizing a bs with
  | zero => cases got; rfl
  | succ n ih =>
    simp only [fetch] at got
    split at got
    · rename_i b cs _ rest
      cases got
      simp [ih rest]
    · cases got

theorem fetch_byte {h k : Heap} {a n : Nat} {bs : List UInt8} (one : fetch h a n = some bs)
    (two : fetch k a n = some bs) (x : Nat) (lo : a ≤ x) (hi : x < a+n) : k x = h x := by
  induction n generalizing a bs with
  | zero => omega
  | succ n ih =>
    simp only [fetch] at one two
    split at one
    · rename_i b cs hb rest
      cases one
      split at two
      · rename_i b' cs' hb' rest'
        cases two
        by_cases eq : x = a
        · rw [eq,hb,hb']
        · exact ih rest rest' (by omega) (by omega)
      · cases two
    · cases one

/-- Equal represented values have equal bytes. -/
theorem same_bytes {h k : Heap} {a : Nat} {t : Ty} {bs cs : List UInt8}
    (one : fetch h a t.size = some bs) (two : fetch k a t.size = some cs)
    (eq : BitVec.ofNat 64 (join cs) = BitVec.ofNat 64 (join bs)) (x : Nat)
    (hit : Contains ⟨a,t.size⟩ x) : k x = h x := by
  have l1 := fetch_length one
  have l2 := fetch_length two
  have b1 := join_lt bs
  have b2 := join_lt cs
  have top : 256^t.size ≤ 2^64 := by cases t <;> decide
  rw [l1] at b1
  rw [l2] at b2
  have nat := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nat
  cases join_inj (l2.trans l1.symm) nat
  exact fetch_byte one two x hit.1 hit.2

/-- `post` receives the returned word and heap. A run that does not return
is only possible on a stack without room for `limit` slots. -/
def Outcome (l : Layout) (limit : Nat) (post : Word → Heap → Prop) : Res (Word × Bytes) → Prop
  | .ok (v,s) => post v s.heap
  | .error e => Refused l limit e

/-- Bytes of a live region outside the cells whose value changed. -/
def Quiet (l : Layout) (h k : Heap) (changed : Nat → Prop) :=
  ∀ x, (∃ p ∈ l.regions, Contains p x) →
    (∀ i e, table[i]? = some e → changed i → ¬ Contains ⟨l.place i,e.2.2.size⟩ x) → k x = h x

theorem transfer {l : Layout} {base : Nat → Nat} (link : Linked l base) {h : Heap}
    (mapped : Mapped l h) (text : Nat → Word) (limit steps depth : Nat) (name : String) (xs : List Word)
    (v : Word) (values : List Word) (slots : List (Option Cell))
    (run : invoke (cells limit) (program text) steps depth name xs (initial l h) =
      .ok (v,⟨List.zipWith (fun e x => ⟨e.2.2,some x⟩) table values,slots⟩)) :
    Outcome l limit (fun w k => w = v ∧
      (∀ (i : Nat) e x, table[i]? = some e → values[i]? = some x → Stored k (l.place i) e.2.2.size x) ∧
      Quiet l h k (fun i => values[i]? ≠ some (read h (l.place i) 8)))
      (invoke (bytes l) (program text) steps depth name xs ⟨h,[],0⟩) := by
  have rel := simulation (limit := limit) (program text) steps depth name xs _ _ (start link mapped)
  rw [run] at rel
  cases real : invoke (bytes l) (program text) steps depth name xs ⟨h,[],0⟩ with
  | error e => rw [real] at rel; exact rel
  | ok y =>
    rw [real] at rel
    obtain ⟨eq,sim,_⟩ := rel
    have hold : ∀ (i : Nat) e x, table[i]? = some e → values[i]? = some x →
        Stored y.2.heap (l.place i) e.2.2.size x := by
      intro i e x he hx
      obtain ⟨bs,got,value,_⟩ := sim.holds (.glob i) ⟨e.2.2,some x⟩ _
        (by simp [Cells.at,List.getElem?_zipWith,he,hx]) rfl x rfl
      exact ⟨bs,got,value⟩
    refine ⟨eq.symm,hold,?_⟩
    · intro x live quiet
      by_cases inside : ∃ i e, table[i]? = some e ∧ Contains ⟨l.place i,e.2.2.size⟩ x
      · obtain ⟨i,e,he,hit⟩ := inside
        have same : values[i]? = some (read h (l.place i) 8) :=
          Classical.byContradiction (fun ne => quiet i e he ne hit)
        obtain ⟨bs,got,value⟩ := hold i e _ he same
        obtain ⟨cs,old⟩ := mapped i e he
        have eight : e.2.2.size = 8 := by
          have all : ∀ e ∈ table, e.2.2.size = 8 := by decide
          exact all e (List.mem_of_getElem? he)
        refine same_bytes old got ?_ x hit
        rw [value,read,← eight,old,Option.getD_some]
      · refine sim.frame x live fun i y hy hit => inside ?_
        simp only [Cells.at,List.getElem?_zipWith] at hy
        split at hy
        · rename_i e z he hz
          cases Option.some.inj hy
          exact ⟨i,e,he,hit⟩
        · cases hy

/-- An abort of the typed run is an abort of the compiled run. -/
theorem aborts {l : Layout} {base : Nat → Nat} (link : Linked l base) {h : Heap}
    (mapped : Mapped l h) (text : Nat → Word) (limit steps depth : Nat) (name : String) (xs : List Word)
    (run : invoke (cells limit) (program text) steps depth name xs (initial l h) = .error .aborted) :
    ∃ e, invoke (bytes l) (program text) steps depth name xs ⟨h,[],0⟩ = .error e ∧
      (e = .aborted ∨ Refused l limit e) := by
  have rel := simulation (limit := limit) (program text) steps depth name xs _ _ (start link mapped)
  rw [run] at rel
  cases real : invoke (bytes l) (program text) steps depth name xs ⟨h,[],0⟩ with
  | error e => rw [real] at rel; exact ⟨e,rfl,rel⟩
  | ok y => rw [real] at rel; exact False.elim rel

/-! ### Raw effects on the nine cells -/

abbrev Cfinv := "zexecute_aarch64_instrs_integer_flags_cfinv"
abbrev Axflag := "zexecute_aarch64_instrs_integer_flags_axflag"
abbrev Xaflag := "zexecute_aarch64_instrs_integer_flags_xaflag"
abbrev Setpan := "zexecute_aarch32_instrs_SETPAN_Op_A_txt"
abbrev Sevl := "zexecute_aarch32_instrs_SEVL_Op_A_txt"

/-- Cell order: C, Z, V, N, EL, EL0, PAN, EventRegister, __currentCond. -/
def globals (c z v n el el0 pan event cond : Word) : Cells :=
  ⟨List.zipWith (fun e x => ⟨e.2.2,some x⟩) table [c,z,v,n,el,el0,pan,event,cond],[]⟩

def after (c z v n el el0 pan event cond : Word) (k : Nat) : Word × Cells :=
  (0,⟨(globals c z v n el el0 pan event cond).glob,List.replicate k none⟩)

variable (text : Nat → Word) (c z v n el el0 pan event cond x : Word)

theorem cfinv_cells : invoke (cells 32) (program text) 8 1 Cfinv [x] (globals c z v n el el0 pan event cond) =
    .ok (after ((c ^^^ 18446744073709551615) &&& 1) z v n el el0 pan event cond 4) := by kernel_refl

theorem axflag_cells : invoke (cells 32) (program text) 8 1 Axflag [x] (globals c z v n el el0 pan event cond) =
    .ok (after (c &&& ((v ^^^ 18446744073709551615) &&& 1)) (z ||| v) 0 0 el el0 pan event cond 15) := by
  kernel_refl

theorem xaflag_cells : invoke (cells 32) (program text) 8 1 Xaflag [x] (globals c z v n el el0 pan event cond) =
    .ok (after (c ||| z) (z &&& c) (((c ^^^ 18446744073709551615) &&& 1) &&& z)
      (((c ^^^ 18446744073709551615) &&& 1) &&& ((z ^^^ 18446744073709551615) &&& 1))
      el el0 pan event cond 21) := by kernel_refl

theorem sevl_cells : invoke (cells 32) (program text) 8 2 Sevl [x] (globals c z v n el el0 pan event cond) =
    .ok (after c z v n el el0 pan 1 cond 7) := by kernel_refl

/-- The SETPAN run with the comparison result supplied as a parameter. -/
def compared (b : Word) : Res (Word × Cells) := do
  let first ← need f3.blocks.head?
  let run := straight (cells 32) (invoke (cells 32) (program text) 8 0)
  let (e,s) ← run (first.code.take 11) (bind [x]) (globals c z v n el el0 pan event cond)
  let (e,s) ← run (first.code.drop 12) (e.set 11 (.int b)) s
  let v ← integer (cells 32) e (.reg 14)
  let (v,s) ← walk (cells 32) (invoke (cells 32) (program text) 8 0) f3 7 (if v = 0 then 17 else 15) e s
  .ok (v,(cells 32).release 0 s)

theorem setpan_open : invoke (cells 32) (program text) 8 1 Setpan [x] (globals c z v n el el0 pan event cond) =
    compared text c z v n el el0 pan event cond x (if el = el0 then 0 else 1) := by kernel_refl

theorem compared_same : compared text c z v n el el0 pan event cond x 0 =
    .ok (after c z v n el el0 pan event cond 6) := by kernel_refl

theorem compared_other : compared text c z v n el el0 pan event cond x 1 =
    .ok (after c z v n el el0 x event cond 6) := by kernel_refl

theorem setpan_cells : invoke (cells 32) (program text) 8 1 Setpan [x] (globals c z v n el el0 pan event cond) =
    .ok (after c z v n el el0 (if el = el0 then pan else x) event cond 6) := by
  rw [setpan_open]
  by_cases h : el = el0
  · rw [if_pos h,if_pos h,compared_same]
  · rw [if_neg h,if_neg h,compared_other]

/-! ### The Sail clauses

The nine cells these clauses and decoders name. The model compares PSTATE.EL with the
constant EL0, whose C copy is filled in when the model starts. -/

structure Regs where
  c : BitVec 1
  z : BitVec 1
  v : BitVec 1
  n : BitVec 1
  el : BitVec 2
  pan : BitVec 1
  event : BitVec 1
  cond : BitVec 4

def Sail.EL0 : BitVec 2 := 0
def Sail.cfinv (s : Regs) : Regs := {s with c := ~~~s.c}
def Sail.axflag (s : Regs) : Regs :=
  let n := 0; let z := s.z ||| s.v; let c := s.c &&& ~~~s.v; let v := 0
  {s with n := n, z := z, c := c, v := v}
def Sail.xaflag (s : Regs) : Regs :=
  let n := ~~~s.c &&& ~~~s.z; let z := s.z &&& s.c; let c := s.c ||| s.z; let v := ~~~s.c &&& s.z
  {s with n := n, z := z, c := c, v := v}
def Sail.setpan (value : BitVec 1) (s : Regs) : Regs :=
  if s.el ≠ Sail.EL0 then {s with pan := value} else s
def Sail.sevl (s : Regs) : Regs := {s with event := 1}

def wide {k : Nat} (b : BitVec k) : Word := b.setWidth 64

/-- The generated C stores every small bitvector zero extended in 64 bits. -/
def words (s : Regs) : List Word :=
  [wide s.c,wide s.z,wide s.v,wide s.n,wide s.el,wide Sail.EL0,wide s.pan,wide s.event,wide s.cond]

def Represents (l : Layout) (h : Heap) (s : Regs) : Prop :=
  ∀ (i : Nat) e x, table[i]? = some e → (words s)[i]? = some x → Stored h (l.place i) e.2.2.size x

theorem Represents.mapped {l : Layout} {h : Heap} {s : Regs} (rep : Represents l h s) :
    Mapped l h := by
  intro i e he
  have lt : i < (words s).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨bs,got,_⟩ := rep i e _ he (List.getElem?_eq_getElem lt)
  exact ⟨bs,got⟩

/-- Registers a clause may assign, as cell numbers. -/
def Writes (cells : List Nat) (l : Layout) (h k : Heap) : Prop :=
  ∀ x, (∃ p ∈ l.regions, Contains p x) →
    (∀ i ∈ cells, ¬ Contains ⟨l.place i,8⟩ x) → k x = h x

theorem table_eight (i : Nat) (e : Nat × Nat × Ty) (he : table[i]? = some e) : e.2.2.size = 8 := by
  have all : ∀ e ∈ table, e.2.2.size = 8 := by decide
  exact all e (List.mem_of_getElem? he)

theorem initial_words {l : Layout} {h : Heap} {s : Regs} (rep : Represents l h s) :
    initial l h = globals (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el) (wide Sail.EL0)
      (wide s.pan) (wide s.event) (wide s.cond) := by
  have r (i : Nat) (hi : i < 9) := (rep i (table[i]'hi) ((words s)[i]'hi)
    (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi)).eq
  have r0 := r 0 (by decide); have r1 := r 1 (by decide); have r2 := r 2 (by decide)
  have r3 := r 3 (by decide); have r4 := r 4 (by decide); have r5 := r 5 (by decide)
  have r6 := r 6 (by decide); have r7 := r 7 (by decide); have r8 := r 8 (by decide)
  simp only [table,words,List.getElem_cons_zero,List.getElem_cons_succ] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [initial,globals,table,List.mapIdx_cons,List.mapIdx_nil,List.zipWith_cons_cons,
    List.zipWith_nil_left,Nat.zero_add,Nat.reduceAdd,r0,r1,r2,r3,r4,r5,r6,r7,r8]

/-- One clause from an arbitrary represented state. `writes` lists the cells
whose bytes can differ. All other bytes of every live region are equal,
including the pending exception flag and every unlisted register. -/
theorem clause {l : Layout} {base : Nat → Nat} (link : Linked l base) {h : Heap}
    {s t : Regs} (rep : Represents l h s) (text : Nat → Word) (limit steps depth k : Nat)
    (name : String) (x : Word) (writes : List Nat)
    (run : invoke (cells limit) (program text) steps depth name [x] (globals (wide s.c) (wide s.z) (wide s.v)
      (wide s.n) (wide s.el) (wide Sail.EL0) (wide s.pan) (wide s.event) (wide s.cond)) =
      .ok (after (wide t.c) (wide t.z) (wide t.v) (wide t.n) (wide t.el) (wide Sail.EL0)
        (wide t.pan) (wide t.event) (wide t.cond) k))
    (only : ∀ i, i ∉ writes → (words t)[i]? = (words s)[i]?) :
    Outcome l limit (fun v k => v = 0 ∧ Represents l k t ∧ Writes writes l h k)
      (invoke (bytes l) (program text) steps depth name [x] ⟨h,[],0⟩) := by
  rw [← initial_words rep] at run
  have out := transfer link rep.mapped text limit steps depth name [x] 0 (words t) (List.replicate k none) run
  cases real : invoke (bytes l) (program text) steps depth name [x] ⟨h,[],0⟩ with
  | error e => rw [real] at out; exact out
  | ok y =>
    rw [real] at out
    refine ⟨out.1,out.2.1,fun a live quiet => out.2.2 a live fun i e he changed hit => ?_⟩
    rw [table_eight i e he] at hit
    refine changed ?_
    have inner : i ∉ writes := fun mem => quiet i mem hit
    rw [only i inner]
    have lt : i < (words s).length := (List.getElem?_eq_some_iff.mp he).1
    rw [List.getElem?_eq_getElem lt,← table_eight i e he]
    exact congrArg some (rep i e _ he (List.getElem?_eq_getElem lt)).eq.symm

/-! ### Bit identities on zero-extended values -/

theorem not_bit (a : BitVec 1) : (wide a ^^^ 18446744073709551615) &&& 1 = wide (~~~a) := by
  revert a; decide

theorem or_bit (a b : BitVec 1) : wide a ||| wide b = wide (a ||| b) := by
  revert a b; decide

theorem and_bit (a b : BitVec 1) : wide a &&& wide b = wide (a &&& b) := by
  revert a b; decide

theorem level (a b : BitVec 2) : wide a = wide b ↔ a = b := by
  revert a b; decide

section
variable {l : Layout} {base : Nat → Nat} (link : Linked l base) {h : Heap}
  {s : Regs} (rep : Represents l h s) (text : Nat → Word)
include link rep

theorem cfinv (x : Word) :
    Outcome l 32 (fun v k => v = 0 ∧ Represents l k (Sail.cfinv s) ∧ Writes [0] l h k)
      (invoke (bytes l) (program text) 8 1 Cfinv [x] ⟨h,[],0⟩) := by
  refine clause link rep text 32 8 1 4 Cfinv x [0] ?_ ?_
  · rw [cfinv_cells,not_bit]; rfl
  · intro i out
    match i with
    | 0 => simp at out
    | i+1 => rfl

theorem axflag (x : Word) :
    Outcome l 32 (fun v k => v = 0 ∧ Represents l k (Sail.axflag s) ∧ Writes [0,1,2,3] l h k)
      (invoke (bytes l) (program text) 8 1 Axflag [x] ⟨h,[],0⟩) := by
  refine clause link rep text 32 8 1 15 Axflag x [0,1,2,3] ?_ ?_
  · rw [axflag_cells,not_bit,and_bit,or_bit]; rfl
  · intro i out
    match i with
    | 0 | 1 | 2 | 3 => simp at out
    | i+4 => rfl

theorem xaflag (x : Word) :
    Outcome l 32 (fun v k => v = 0 ∧ Represents l k (Sail.xaflag s) ∧ Writes [0,1,2,3] l h k)
      (invoke (bytes l) (program text) 8 1 Xaflag [x] ⟨h,[],0⟩) := by
  refine clause link rep text 32 8 1 21 Xaflag x [0,1,2,3] ?_ ?_
  · rw [xaflag_cells,not_bit,not_bit,and_bit,and_bit,and_bit,or_bit]; rfl
  · intro i out
    match i with
    | 0 | 1 | 2 | 3 => simp at out
    | i+4 => rfl

theorem setpan (value : BitVec 1) :
    Outcome l 32 (fun v k => v = 0 ∧ Represents l k (Sail.setpan value s) ∧ Writes [6] l h k)
      (invoke (bytes l) (program text) 8 1 Setpan [wide value] ⟨h,[],0⟩) := by
  refine clause link rep text 32 8 1 6 Setpan (wide value) [6] ?_ ?_
  · rw [setpan_cells]
    by_cases same : s.el = Sail.EL0
    · rw [if_pos ((level _ _).mpr same)]
      simp only [Sail.setpan,same,ne_eq,not_true_eq_false,if_false]
    · rw [if_neg (fun eq => same ((level _ _).mp eq))]
      simp only [Sail.setpan,ne_eq,same,not_false_eq_true,if_true]
  · intro i out
    unfold Sail.setpan
    split
    · match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | 6 => simp at out
      | i+7 => rfl
    · rfl

theorem sevl (x : Word) :
    Outcome l 32 (fun v k => v = 0 ∧ Represents l k (Sail.sevl s) ∧ Writes [7] l h k)
      (invoke (bytes l) (program text) 8 2 Sevl [x] ⟨h,[],0⟩) := by
  refine clause link rep text 32 8 2 7 Sevl x [7] ?_ ?_
  · rw [sevl_cells]; rfl
  · intro i out
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | 7 => simp at out
    | i+8 => rfl
end

/-- With `8*limit` free aligned stack bytes the run returns. -/
theorem returns {l : Layout} {at_ limit : Nat} (room : Roomy l at_ limit) {post : Word → Heap → Prop}
    {r : Res (Word × Bytes)} (out : Outcome l limit post r) :
    ∃ v s, r = .ok (v,s) ∧ post v s.heap := by
  cases r with
  | error e => exact absurd ⟨at_,room⟩ out.2
  | ok y => exact ⟨y.1,y.2,rfl,out⟩

/-! ### The premises have an instance for every register state -/

def putWords (h : Heap) : List (Nat × Word) → Heap
  | [] => h
  | (a,v)::xs => putWords (put h a ((split 8 v.toNat).map some)) xs

/-- PSTATE at 4096, then EL0, the event and the condition, and a stack at 8192. -/
def sample : Layout where
  regions := [⟨4096,256⟩,⟨4352,8⟩,⟨4360,8⟩,⟨4368,8⟩]
  place k := match table[k]? with
    | some e => [4096,4352,4360,4368].getD e.1 0 + e.2.1
    | none => 0
  slot n := some (8192 + 8*n)

def sampleBase (i : Nat) : Nat := [4096,4352,4360,4368].getD i 0

theorem sample_linked : Linked sample sampleBase where
  objects := by
    intro i s hs
    match i with
    | 0 | 1 | 2 | 3 => cases hs; simp [sample,sampleBase]
    | i+4 => simp [symbols] at hs
  disjoint := by
    intro i j s t ne hs ht
    match i,j with
    | 0,0 | 1,1 | 2,2 | 3,3 => exact absurd rfl ne
    | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 => cases hs; cases ht; rfl
    | i+4,_ => simp [symbols] at hs
    | 0,j+4 | 1,j+4 | 2,j+4 | 3,j+4 => simp [symbols] at ht
  aligned := by
    intro i lt
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | i+4 => simp [symbols] at lt; omega
  place := by
    intro k e he
    simp only [sample,he,sampleBase]

theorem sample_roomy (limit : Nat) (small : limit ≤ 4096) : Roomy sample 8192 limit where
  slot := fun _ _ => rfl
  regions := by simp [sample]
  top := by omega
  aligned := rfl

theorem putWords_outside (xs : List (Nat × Word)) (h : Heap) (x : Nat)
    (out : ∀ p ∈ xs, x < p.1 ∨ p.1 + 8 ≤ x) : putWords h xs x = h x := by
  induction xs generalizing h with
  | nil => rfl
  | cons p xs ih =>
    rw [putWords,ih _ (fun q mem => out q (List.mem_cons_of_mem _ mem))]
    apply put_outside
    rw [List.length_map,split_length]
    exact out p List.mem_cons_self

theorem putWords_fetch (xs : List (Nat × Word)) (h : Heap)
    (sep : xs.Pairwise (fun p q => p.1 + 8 ≤ q.1 ∨ q.1 + 8 ≤ p.1)) :
    ∀ p ∈ xs, fetch (putWords h xs) p.1 8 = some (split 8 p.2.toNat) := by
  induction xs generalizing h with
  | nil => intro p mem; cases mem
  | cons q xs ih =>
    intro p mem
    rw [putWords]
    obtain ⟨here,rest⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp mem with rfl | mem
    · have base := fetch_put h p.1 (split 8 p.2.toNat)
      rw [split_length] at base
      rw [← base]
      apply fetch_same
      intro x lo hi
      apply putWords_outside
      intro q hq
      have := here q hq
      omega
    · exact ih _ rest p mem

def sampleHeap (s : Regs) : Heap :=
  putWords (fun _ => some 0) ((List.range 9).zipWith (fun i x => (sample.place i,x)) (words s))

/-- Every register state satisfies all premises of the body theorems. -/
theorem sample_state (s : Regs) : Represents sample (sampleHeap s) s := by
  have sep : ((List.range 9).zipWith (fun i x => (sample.place i,x)) (words s)).Pairwise
      (fun p q => p.1 + 8 ≤ q.1 ∨ q.1 + 8 ≤ p.1) := by
    simp [List.range,List.range.loop,words,sample,table,List.pairwise_cons]
  intro i e x he hx
  have lt : i < 9 := (List.getElem?_eq_some_iff.mp hx).1
  have got : fetch (sampleHeap s) (sample.place i) 8 = some (split 8 x.toNat) :=
    putWords_fetch _ _ sep (sample.place i,x)
      (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zipWith,List.getElem?_range lt,hx]))
  refine ⟨_,by rw [table_eight i e he]; exact got,?_⟩
  rw [join_split]
  exact norm_size .i64 x

#print axioms sample_state
#print axioms transfer
#print axioms aborts
#print axioms cfinv
#print axioms axflag
#print axioms xaflag
#print axioms setpan
#print axioms sevl
#print axioms returns
#print axioms sample_linked
#print axioms sample_roomy
end NiuePay.SemanticsBodies
