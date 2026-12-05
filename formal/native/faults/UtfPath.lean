import Diagnostics

namespace Norito.Native.Diagnostics

/-- Run the actual descending-tail decision for each byte still to be read.
The helper predicate affects the caller's normal result, never a tail diagnostic. -/
def nativeTail (bad : Nat × Nat) (i counter len : Nat) : Nat → Option Nat
  | 0 => none
  | r+1 => (tailMachine bad i counter len).orElse fun _ =>
      nativeTail bad i ((counter+(2^64-1))%2^64) len r

def sourceTail (bad : Nat × Nat) (i len : Nat) : Nat → Option Nat
  | 0 => none
  | r+1 => (tailCore bad i (r+1) len).orElse fun _ => sourceTail bad i len r

theorem entireTail (bad : Nat × Nat) (i len : BitVec 64) (r : Nat) (size : r < 2^64) :
    nativeTail bad i.toNat ((i.toNat+r)%2^64) len.toNat r =
    sourceTail bad i.toNat len.toNat r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    let rem := BitVec.ofNat 64 (k+1)
    have val : rem.toNat = k+1 := Nat.mod_eq_of_lt size
    have agrees := tailSelection bad i rem len (by rw [val]; omega)
    rw [val] at agrees
    have prev := previousCounter i.toNat (k+1) (by omega)
    simp only [Nat.add_one_sub_one] at prev
    simp only [nativeTail,sourceTail,agrees,prev,ih (by omega)]

def checkedRun (machine : Bool) (g : Chunk) (bad : Nat × Nat) (accept : Nat → Bool)
    (i stop len : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 =>
    let chunk := if machine then machineChunk g i stop len else coreChunk g i stop len
    chunk.orElse fun _ =>
      if stop < i then none else
      if stop-i < 8 then
        if machine then nativeTail bad i stop len (stop-i) else sourceTail bad i len (stop-i)
      else if accept i then checkedRun machine g bad accept (if machine then (i+8)%2^64 else i+8) stop len k
      else none

/-- X24 starts at stop−start. At every successful chunk, X19 has advanced by
eight, X24 is the difference to the same end, and neither the address nor the
next cursor wraps. The fuel bound includes the first short tail. -/
theorem chunkAdvances (i stop : Nat) (size : stop < 2^64) (chunk : 8 ≤ stop-i) :
    (i+8)%2^64 = i+8 ∧ (stop-i)-8 = stop-(i+8) ∧ (stop-(i+8))/8+1 = (stop-i)/8 := by
  rw [Nat.mod_eq_of_lt (by omega : i+8 < 2^64)]
  omega

theorem checkedRunsAgree (g : Chunk) (bad : Nat × Nat) (accept : Nat → Bool)
    (i stop len : BitVec 64) (fuel : Nat) (small : ∀ p ∈ g.bytes, p.1 < 8) :
    checkedRun true g bad accept i.toNat stop.toNat len.toNat fuel =
    checkedRun false g bad accept i.toNat stop.toNat len.toNat fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [checkedRun,↓reduceIte,Bool.false_eq_true,chunkSelection g i stop len small]
    cases coreChunk g i.toNat stop.toNat len.toNat <;> simp only [Option.orElse_none,Option.orElse_some]
    split
    · rfl
    · rename_i ordered
      split
      · have t := entireTail bad i len (stop.toNat-i.toNat) (by have := stop.isLt; omega)
        rw [initialCounter i stop (by omega)] at t; exact t
      · rename_i long
        split
        · have h := chunkAdvances i.toNat stop.toNat stop.isLt (by omega)
          rw [h.1]
          let next := BitVec.ofNat 64 (i.toNat+8)
          have nextVal : next.toNat = i.toNat+8 := h.1
          simpa only [nextVal] using ih next
        · rfl


theorem sourceTailInside (bad : Nat × Nat) (i len k : Nat) (size : len < 2^64) (fit : i+k ≤ len) :
    sourceTail bad i len k = none := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp [sourceTail,tailCore,show ¬2^64 ≤ i+r by omega,show ¬len ≤ i+r by omega,ih (by omega)]

theorem bytesInside (i len : Nat) (rows : List (Nat × Nat)) (fit : i+8 ≤ len)
    (small : ∀ p ∈ rows, p.1 < 8) : coreBytes i len rows = none := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,pc⟩ := p
    have h := small (k,pc) (List.mem_cons_self ..)
    change k < 8 at h
    simp [coreBytes,show ¬len ≤ i+k by omega,ih (fun p hp => small p (List.mem_cons_of_mem _ hp))]

theorem checkedSourceInside (g : Chunk) (bad : Nat × Nat) (accept : Nat → Bool) (i stop len fuel : Nat)
    (size : len < 2^64) (ordered : i ≤ stop) (fit : stop ≤ len) (small : ∀ p ∈ g.bytes, p.1 < 8) :
    checkedRun false g bad accept i stop len fuel = none := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases short : stop-i < 8
    · simp [checkedRun,coreChunk,show ¬stop < i by omega,short,sourceTailInside bad i len (stop-i) size (by omega)]
    · simp [checkedRun,coreChunk,show ¬stop < i by omega,short,bytesInside i len _ (by omega) small]
      intro _
      exact ih _ (by omega)

def exhausting (i stop : Nat) : Nat → Bool
  | 0 => true
  | k+1 => if 8 ≤ stop-i then exhausting (i+8) stop k else false

theorem fuelSufficient (i stop fuel : Nat) (bound : (stop-i)/8 < fuel) :
    exhausting i stop fuel = false := by
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
    unfold exhausting
    split
    · exact ih _ (by omega)
    · rfl

def utfEntry (g : Chunk) (bad : Nat × Nat) (accept : Nat → Bool) (i stop len : Nat) :=
  if stop < i ∨ len < stop then checkedRun true g bad accept i stop len ((stop-i)/8+1) else none

theorem utfSelectsSource (g : Chunk) (bad : Nat × Nat) (accept : Nat → Bool) (i stop len : BitVec 64)
    (small : ∀ p ∈ g.bytes, p.1 < 8) :
    utfEntry g bad accept i.toNat stop.toNat len.toNat =
    checkedRun false g bad accept i.toNat stop.toNat len.toNat ((stop.toNat-i.toNat)/8+1) ∧
    exhausting i.toNat stop.toNat ((stop.toNat-i.toNat)/8+1) = false := by
  constructor
  · unfold utfEntry
    split
    · exact checkedRunsAgree _ _ _ _ _ _ _ small
    · symm; exact checkedSourceInside _ _ _ _ _ _ _ len.isLt (by omega) (by omega) small
  · apply fuelSufficient; omega


/-- All four roots either return, tail-call utf8_block, or follow a normal PC within
this finite set. Conditional branches are overapproximated in both directions. -/
def utfSucc (helper memcpy pc w : Nat) : Option (List Nat) := do
  if w == 0xd65f03c0 then return []
  if w &&& 0x7c000000 == 0x14000000 then
    let tgt ← relative pc (bits w 0 26) 26 4
    if bits w 31 1 == 1 then
      guard (tgt == memcpy)
      return [pc+4]
    if tgt == helper then return []
    return [tgt]
  let t := w &&& 0x7e000000
  if w &&& 0xff000010 == 0x54000000 || t == 0x34000000 || t == 0x36000000 then
    let width := if t == 0x36000000 then 14 else 19
    return [pc+4, ← relative pc (bits w 5 width) width 4]
  guard ([4,5,6,7,8,9,12,13,14,15].contains (bits w 25 4))
  return [pc+4]

def regionClosed (rows : List (Nat × Nat)) (roots fatal : List Nat) (helper memcpy : Nat) : Bool :=
  let pcs := rows.map Prod.fst
  roots.all pcs.contains && rows.all fun (pc,w) =>
    !fatal.contains pc && ((utfSucc helper memcpy pc w).map fun ns => ns.all pcs.contains).getD false

inductive InRegion (rows : List (Nat × Nat)) (roots : List Nat) (helper memcpy : Nat) : Nat → Prop where
  | root (pc) : pc ∈ roots → InRegion rows roots helper memcpy pc
  | step {pc w ns q} : InRegion rows roots helper memcpy pc → (pc,w) ∈ rows →
      utfSucc helper memcpy pc w = some ns → q ∈ ns → InRegion rows roots helper memcpy q

theorem closedExcludes (rows : List (Nat × Nat)) (roots fatal : List Nat) (helper memcpy : Nat)
    (h : regionClosed rows roots fatal helper memcpy = true) (p : Nat)
    (reached : InRegion rows roots helper memcpy p) : p ∉ fatal := by
  simp only [regionClosed,Bool.and_eq_true,List.all_eq_true] at h
  have inside : p ∈ rows.map Prod.fst := by
    induction reached with
    | root pc root => simpa using h.1 pc root
    | step _ member edges next _ =>
      have atPC := h.2 _ member
      simp [edges] at atPC
      simpa using atPC.2 _ next
  obtain ⟨⟨pc,w⟩,mem,eq⟩ := List.mem_map.mp inside
  have valid := h.2 _ mem
  simp at valid
  exact eq ▸ valid.1

/-- Glue the chunk's decoded last CMP, helper call, X19/X24 cursor update,
and two terminal paths to the caller's region. All four root addresses are
checked by regionClosed against actual linked words. -/
def utfLinks (pc helper : Nat) (chunk tail : List Nat) : Option (List Nat) := do
  guard (chunk.length == 8 && chunk.take 2 == [0xf8736af5,0xaa1503e0] &&
    chunk[2]! &&& 0xfc000000 == 0x94000000 &&
    (← relative (pc+208) (bits chunk[2]! 0 26) 26 4) == helper &&
    chunk[3]! &&& 0xff00001f == 0x34000000 &&
    (chunk.drop 4).take 3 == [0x91002273,0xaa1503e1,0xeb13029f])
  let ret ← relative (pc+212) (bits chunk[3]! 5 19) 19 4
  let (.hs,loop) ← bcond (pc+228) chunk[7]! | none
  guard (loop == pc+100 && tail.length == 4 && tail[0]! == 0xeb14027f &&
         tail[2]! == 0xd2800000 && tail[3]! == 0xd10006e8)
  let (.eq,empty) ← bcond (pc+276) tail[1]! | none
  return [pc+52,ret,empty,pc+332]

end Norito.Native.Diagnostics


