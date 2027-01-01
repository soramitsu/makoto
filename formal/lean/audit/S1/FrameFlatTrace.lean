import FrameFlatOrigin
import FrameVectorReadExact
import FrameVectorReadAliases

/-! The rows that the diagnostic program frame_rows.mkt prints before each
    pass of the interpreter, written from the model. A row has the statement
    count and, from the first call to the running one, for every frame its
    function, what its return owes, its position in the code and its slots.
    A block has a number in the order in which the row names the blocks and
    the count of its holders. The host's own holders are part of the count. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory (Heap Slot File Roots owners)
open Vector (Allocator)
open Vector.Readback (Reader Faithful readCell writeCell readLink)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

local notation "vals" => Storage.Memory.values

def addresses (frames : List (Point File)) : List Nat :=
  frames.flatMap fun u => u.slots.toList.filterMap Slot.address

def cell (h : Heap) (named holders : List Nat) : Slot → Vector.Readback.Cell
  | .val v => .owned v
  | .shared a => .shared (named.eraseDups.idxOf a) (holders.count a) (h.shared a)
  | _ => .empty

structure Shown where
  fn : Nat
  link : Cursor.Link
  pc : Nat
  slots : List Vector.Readback.Cell

def show_ (h : Heap) (named holders : List Nat) (u : Point File) : Shown :=
  ⟨u.fn,u.link,u.pc,u.slots.toList.map (cell h named holders)⟩

structure View where
  ticks : Nat
  frames : List Shown

/-- `line` has the first call at its head. -/
def observe (host : List Nat) (n : Nat) (h : Heap) (line : List (Point File)) : View :=
  ⟨n,line.map (show_ h (addresses line) (host ++ addresses line))⟩

def writeShown (f : Shown) : List Nat :=
  f.fn :: (Vector.Trace.link f.link ++ f.pc :: f.slots.length :: f.slots.flatMap writeCell)

def encode (v : View) : List Nat := v.ticks :: v.frames.length :: v.frames.flatMap writeShown

def row (host : List Nat) (n : Nat) (h : Heap) (frames : List (Point File)) : List Nat :=
  encode (observe host n h frames.reverse)

abbrev Rows := List (List Nat)

/-- All rows of a run with its statement count and answer. -/
def collect (a : Allocator) (host : List Nat) (p : Program) : Nat → Stored → Rows →
    Option (Rows × Nat × Bool)
  | _, ⟨h,.returned n x s⟩, rows => (answer ⟨h,.returned n x s⟩).map fun r => (rows.reverse,r)
  | fuel+1, ⟨h,.active n frames⟩, rows => do
    let w ← step (blocks a host) p ⟨h,.active n frames⟩
    collect a host p fuel w (row host n h frames :: rows)
  | 0, ⟨_,.active _ _⟩, _ => none

/-! The numbers of a row stand for the blocks of the heap. -/

variable {a b : Nat} {host : List Nat} {line frames : List (Point File)} {h : Heap}
    {u : Point File} {rest : List (Point File)} {x : Slot} {n i j : Nat}

private theorem filterCount (s : List Slot) (a : Nat) :
    (s.filterMap Slot.address).count a = (s.map Slot.address).count (some a) := by
  induction s with
  | nil => rfl
  | cons x s ih => cases x <;> simp [Slot.address,List.count_cons,ih]

theorem holders (host : List Nat) (u : Point File) (rest : List (Point File)) (a : Nat) :
    (host ++ addresses (u::rest).reverse).count a =
      owners (around host (rest.map Point.slots)) u.slots a := by
  have all : ∀ l : List (Point File), (addresses l).count a =
      (Storage.Memory.waiting (around host (l.map Point.slots))).count (some a) := by
    intro l
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [addresses,List.flatMap_cons,List.count_append] at ih ⊢
      rw [ih,filterCount]
      simp [Storage.Memory.waiting,Storage.Memory.activeAddresses,around]
  have turn : (addresses (u::rest).reverse).count a = (addresses (u::rest)).count a := by
    simp only [addresses,List.count_flatMap]
    exact (List.Perm.sum_nat ((List.reverse_perm _).map _))
  rw [List.count_append,turn,all]
  simp only [owners,around,Storage.Memory.waiting,Storage.Memory.activeAddresses,
    List.map_cons,List.flatMap_cons,List.count_append]
  omega

theorem reachable (mem : u ∈ line) (hit : u.slots[i]? = some (.shared a)) : a ∈ addresses line :=
  List.mem_flatMap.mpr ⟨u,mem,List.mem_filterMap.mpr ⟨_,
    by simpa using Array.mem_of_getElem? hit,rfl⟩⟩

/-- Two slots have the same number exactly when they hold the same block,
    even if two blocks have equal contents. -/
theorem sameNumber {v : Point File} (mu : u ∈ line) (mv : v ∈ line)
    (left : u.slots[i]? = some (.shared a)) (right : v.slots[j]? = some (.shared b)) :
    (addresses line).eraseDups.idxOf a = (addresses line).eraseDups.idxOf b ↔ a = b :=
  Vector.Readback.alias (reachable mu left) (reachable mv right)

/-! A row can be read back in one way only. -/

def readShown : Reader Shown
  | fn::raw => do
    let (l,pc::n::rest) ← readLink raw | none
    let (s,tail) ← Vector.Readback.many readCell n rest
    return (⟨fn,l,pc,s⟩,tail)
  | _ => none

def decode : List Nat → Option View
  | n::count::raw => do
    let (frames,[]) ← Vector.Readback.many readShown count raw | none
    return ⟨n,frames⟩
  | _ => none

theorem faithfulShown : Faithful readShown writeShown := by
  intro raw x tail ok
  unfold readShown at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨l,_|⟨pc,_|⟨n,rest⟩⟩⟩,links,ok⟩ := ok
    · contradiction
    · contradiction
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨slots,left⟩,cells,rfl,rfl⟩ := ok
    obtain ⟨rfl,_⟩ := Vector.Readback.faithfulLink links
    obtain ⟨rfl,rfl,body⟩ := Vector.Readback.faithfulCell.many _ cells
    exact ⟨by simp [writeShown],by simp [writeShown,readShown,Vector.Readback.link,body]⟩
  · contradiction

variable {raw extra : List Nat} {view : View}

theorem canonical (ok : decode raw = some view) :
    raw = encode view ∧ ∀ more, more ≠ [] → decode (raw ++ more) = none := by
  unfold decode at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨frames,_|⟨n,rest⟩⟩,all,done⟩ := ok
    · cases done
      obtain ⟨rfl,same,again⟩ := faithfulShown.many _ all
      simp only [List.append_nil] at same
      subst_vars
      refine ⟨rfl,?_⟩
      rintro (_|⟨x,xs⟩) more
      · contradiction
      · simp [decode,again]
    · contradiction
  · contradiction

theorem truncation (ok : decode (raw ++ extra) = some view) (more : extra ≠ []) :
    decode raw = none := by
  cases parsed : decode raw with
  | none => rfl
  | some => rw [(canonical parsed).2 _ more] at ok; contradiction

theorem sameView {other : List Nat} {v : View} (a : decode raw = some view)
    (b : decode other = some v) : raw = other ↔ view = v := by
  constructor
  · rintro rfl
    exact Option.some.inj (a.symm.trans b)
  · rintro rfl
    exact (canonical a).1.trans (canonical b).1.symm

theorem cellBack {ts : List Ty} {s : File} (typed : Typed ts (vals h s)) (proper : FileProper h s)
    (mem : x ∈ s) (named kept tail : List Nat) :
    readCell (writeCell (cell h named kept x) ++ tail) = some (cell h named kept x,tail) := by
  have ok := proper x mem
  cases x with
  | uninit => rfl
  | val v =>
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
    have size : i < ts.length := by
      rw [← typed.1]
      simpa [Storage.Memory.values] using (Array.getElem?_eq_some_iff.mp hit).choose
    have fits : Fits v ts[i] := typed.2 i _ _
      (by simp [RuntimeFrame.read,Storage.Memory.values,hit,Slot.contents])
      (List.getElem?_eq_getElem size)
    simp [cell,writeCell,readCell,Vector.Readback.value fits]
  | shared a =>
    obtain ⟨xs,words⟩ := ok
    simp [cell,writeCell,readCell,words,Vector.Readback.array]
  | _ => exact absurd ok id

/-- Every state of a kernel run has a row that reads back as that state. -/
theorem shownBack (typed : ∀ u ∈ line, ∃ ts, Typed ts (vals h u.slots))
    (proper : ∀ u ∈ line, FileProper h u.slots) :
    decode (encode (observe host n h line)) = some (observe host n h line) := by
  have frames := Vector.Readback.sequence (item := readShown)
    (write := fun u => writeShown (show_ h (addresses line) (host ++ addresses line) u))
    (observe := show_ h (addresses line) (host ++ addresses line)) line [] (by
      intro u mem tail
      obtain ⟨ts,ok⟩ := typed u mem
      have slots := Vector.Readback.sequence (item := readCell)
        (write := fun x => writeCell (cell h (addresses line) (host ++ addresses line) x))
        (observe := cell h (addresses line) (host ++ addresses line)) u.slots.toList tail
        (fun x inside => cellBack ok (proper u mem) (by simpa using inside) _ _)
      simp only [Array.length_toList] at slots
      simp [writeShown,show_,readShown,Vector.Readback.link,List.flatMap_map,slots])
  simp only [List.append_nil] at frames
  simp [encode,observe,decode,List.flatMap_map,frames]

variable {fs : Signatures} {p : Program}

theorem readBack (ok : Ready fs p ⟨h,.active n frames⟩) :
    decode (row host n h frames) = some (observe host n h frames.reverse) := by
  apply shownBack
  · intro u mem
    obtain ⟨v,reads,beside⟩ := ok.typed
    cases reads
    exact beside.typed (look h u) (List.mem_map_of_mem (List.mem_reverse.mp mem))
  · exact fun u mem => ok.sound u (List.mem_reverse.mp mem)

/-! The addresses that the allocator picks leave no trace in a row. -/

def moved (rename : Nat → Nat) (u : Point File) : Point File :=
  { u with slots := u.slots.map (Vector.Readback.freshSlot rename) }

theorem invariant {rename : Nat → Nat} {g : Heap} (one : Function.Injective rename)
    (shared : ∀ a, g.shared (rename a) = h.shared a) (host : List Nat) (n : Nat)
    (frames : List (Point File)) :
    row (host.map rename) n g (frames.map (moved rename)) = row host n h frames := by
  have named : ∀ l : List (Point File), addresses (l.map (moved rename)) = (addresses l).map rename := by
    intro l
    have slots : Slot.address ∘ Vector.Readback.freshSlot rename =
        fun x => x.address.map rename := by
      funext x
      cases x <;> rfl
    simp only [addresses,List.flatMap_map,moved,Array.toList_map,List.filterMap_map,
      slots,List.map_flatMap,List.map_filterMap]
  have cells (xs ys : List Nat) :
      cell g (xs.map rename) (ys.map rename) ∘ Vector.Readback.freshSlot rename = cell h xs ys := by
    funext x
    cases x with
    | shared a =>
      simp [Vector.Readback.freshSlot,cell,(Vector.Readback.stable one xs a).1,
        (Vector.Readback.stable one ys a).2,shared]
    | _ => rfl
  simp only [row,observe,← List.map_reverse,named,← List.map_append,List.map_map]
  congr 2
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_def,show_,moved,Array.toList_map,List.map_map]
  rw [show (fun x => cell g ((addresses frames.reverse).map rename)
      ((host ++ addresses frames.reverse).map rename) (Vector.Readback.freshSlot rename x)) =
      cell h (addresses frames.reverse) (host ++ addresses frames.reverse) from cells _ _]

run_cmd do
  checkNativeProofAxioms ``holders
  checkNativeProofAxioms ``sameNumber
  checkNativeProofAxioms ``canonical
  checkNativeProofAxioms ``truncation
  checkNativeProofAxioms ``sameView
  checkNativeProofAxioms ``readBack
  checkNativeProofAxioms ``invariant

end NativeProof.Frames.Flat
