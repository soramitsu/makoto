namespace Norito.Release.Utf8BlockSource
abbrev W := BitVec 64
abbrev B := BitVec 8

def byte (w : W) (i : Nat) : B := (w >>> (8*i)).setWidth 8

def bLane (one two three b : B) : Prop :=
  (b < 0xc0 ∨ 0xc2 ≤ b) ∧ b ≤ 0xf4 ∧
  ((0x80 ≤ b ∧ b < 0xc0) ↔ (0xc0 ≤ one ∨ 0xe0 ≤ two ∨ 0xf0 ≤ three)) ∧
  (one = 0xe0 → 0xa0 ≤ b) ∧ (one = 0xed → b < 0xa0) ∧
  (one = 0xf0 → 0x90 ≤ b) ∧ (one = 0xf4 → b < 0x90)

def laneList (one two three : B) : List B → Prop
  | [] => True
  | b :: bs => bLane one two three b ∧ laneList b one two bs

def bytes (w : W) := (List.range 8).map (byte w)

def mask (w repeated : W) :=
  let d := w ^^^ repeated
  ~~~(((d &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f) ||| d)

def packed (w prev : W) : Prop :=
  let lo : W := 0x7f7f7f7f7f7f7f7f
  let hi : W := 0x8080808080808080
  let fast := (w ||| (prev >>> 40)) &&& hi
  let p1 := (w <<< 8) ||| (prev >>> 56)
  let p2 := (w <<< 16) ||| (prev >>> 48)
  let p3 := (w <<< 24) ||| (prev >>> 40)
  let want := (p1 &&& (p1 <<< 1)) ||| (p2 &&& ((p2 &&& lo) + 0x2020202020202020)) |||
      (p3 &&& ((p3 &&& lo) + 0x1010101010101010))
  let present := w &&& ~~~(w <<< 1)
  let bad := w &&& (((w <<< 1) &&& ~~~((w &&& lo) + 0x3e3e3e3e3e3e3e3e)) |||
      ((w &&& lo) + 0x0b0b0b0b0b0b0b0b))
  let a0 := w <<< 2
  let a90 := a0 ||| (w <<< 3)
  let long := (p1 &&& ((p1 &&& lo) + 0x2020202020202020)) &&& hi
  let second : W := if long = 0 then 0 else
    (mask (p1 &&& 0xefefefefefefefef) 0xe0e0e0e0e0e0e0e0 &&& ~~~(a0 ||| ((p1 &&& w) <<< 3))) |||
    (mask p1 0xedededededededed &&& a0) ||| ((p1 &&& ((p1 &&& lo) + 0x0c0c0c0c0c0c0c0c)) &&& a90)
  (fast = 0 → True) ∧ (fast ≠ 0 → (((want ^^^ present) ||| bad ||| second) &&& hi) = 0)

theorem packedLanes (w prev : W) (prior : byte prev 7 ≤ 244) :
    packed w prev ↔ laneList (byte prev 7) (byte prev 6) (byte prev 5) (bytes w) := by
  change packed w prev ↔ laneList _ _ _ [byte w 0,byte w 1,byte w 2,byte w 3,
    byte w 4,byte w 5,byte w 6,byte w 7]
  simp only [packed,laneList,bLane,byte,mask,W,B] at *
  bv_decide (config := {binaryProofs := false, trimProofs := false})
end Norito.Release.Utf8BlockSource
