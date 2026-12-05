import ScalarWindows

namespace Norito.Native.Diagnostics.WordWindows
open Norito.Native.Diagnostics ScalarWindows
set_option maxRecDepth 65536

inductive Tag | unknown | descriptor | encoder | cursor | extent | width | remaining
  deriving DecidableEq, Repr
inductive Flag | other | ordered | widthCmp | room | eight | roomEight | carry deriving DecidableEq, Repr
inductive Need | ordered | widthFits | room | eight | roomEight | wrap deriving DecidableEq, Repr

/-- Three bits per GPR encode its symbolic provenance. Zero forgets the register. -/
def get (regs r : Nat) : Tag := match bits regs (3*r) 3 with
  | 1 => .descriptor | 2 => .encoder | 3 => .cursor | 4 => .extent | 5 => .width
  | 6 => .remaining | _ => .unknown

def put (regs r : Nat) (what : Tag) :=
  regs ^^^ ((bits regs (3*r) 3 ^^^ what.ctorIdx) <<< (3*r))

structure At where
  pc : Nat
  regs : Nat
  flag : Flag
  needs : List Need
  deriving DecidableEq, Repr

def entry (enc : Bool) : At := ⟨0,
  put (put (put 0 0 (if enc then .encoder else .descriptor)) 1
     (if enc then .descriptor else .cursor)) 2 .width, .other, []⟩

/-- Outside the decoded integer and load/store subset all register and flag facts are forgotten.
    Branches still use the full CFG and unrecognised control transfers are rejected by succ. -/
def operands (s : At) (w : Nat) : Nat × Flag := Id.run do
  let d := bits w 0 5
  let n := bits w 5 5
  let m := bits w 16 5
  let a := get s.regs n
  let b := get s.regs m
  let op := w &&& 0xffe0fc00
  if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 || w >>> 26 == 5 then
    return (s.regs,s.flag)
  if w &&& 0xffe0ffe0 == 0xaa0003e0 then return (put s.regs d b,s.flag)
  if w &&& 0xffc00000 == 0xf9400000 then
    let off := bits w 10 12
    return (put s.regs d (if a == .descriptor && off == 1 then .extent else
      if a == .encoder && off == 2 then .cursor else .unknown),s.flag)
  if w == 0xa9402909 then -- LDP X9,X10,[X8]: data pointer and length.
    return (put (put s.regs 9 .unknown) 10 (if a == .descriptor then .extent else .unknown),s.flag)
  if op == 0xeb000000 then
    if d == 31 then return (s.regs,if a == .width && b == .remaining then .widthCmp else .other)
    let sub := a == .extent && b == .cursor
    return (put s.regs d (if sub then .remaining else .unknown),if sub then .ordered else .other)
  if w &&& 0xffe0fc1f == 0xfa402002 then -- CCMP width,remaining,#2,HS.
    return (s.regs,if s.flag == .ordered && a == .width && b == .remaining then .room else .other)
  if w &&& 0xfffffc1f == 0xfa472800 then -- CCMP remaining,#7,#0,HS.
    return (s.regs,if s.flag == .ordered && a == .remaining then .roomEight else .other)
  if w &&& 0xfffffc1f == 0xf100201f then
    return (s.regs,if a == .width then .eight else .other)
  if op == 0xab000000 then
    let sum := (a == .cursor && b == .width) || (a == .width && b == .cursor)
    return (put s.regs d .unknown, if sum then .carry else .other)
  if op == 0x38206800 || w == 0xa9bf7bfd then return (s.regs,s.flag)
  if [0x12800008,0x39406008,0x52800028,0x52800029,0x52801fe8,0x52802289,0x5280228b,
      0x528022c9,0x528022cb,0x529fffe8,0x8a080063,0x910003fd,0x91000508,0x91000529,
      0x9ac22108,0x9ac2212a,0x9ac82468,0x9ac92469,0x9aca246a,0xd2800000,0xd2800008,
      0xd2800009,0xd348fc63,0xd37df048,0xd37df049,0xd37df04a].contains w then
    return (put s.regs d .unknown,s.flag)
  if [0xea09011f,0xea0b015f,0xeb23807f,0xeb23a07f,0xeb23c07f,0xf100045f,
      0xf100085f,0xf1000c5f,0xf100105f,0xf1001c5f].contains w then return (s.regs,.other)
  if [0xf1000508,0xf1000529,0xf100054a].contains w then return (put s.regs d .unknown,.other)
  return (0,.other)

def requirement (s : At) (w q : Nat) : Option Need := do
  guard (w &&& 0xff000010 == 0x54000000)
  let dst ← relative s.pc (bits w 5 19) 19 1
  guard (dst != s.pc+1)
  let c := bits w 0 4
  let taken := q == dst
  let loOrEq := (c == 9 && taken) || (c == 8 && !taken)
  match s.flag with
  | .ordered => if (c == 3 && !taken) || (c == 2 && taken) then some .ordered else none
  | .widthCmp => if loOrEq then some .widthFits else none
  | .room => if loOrEq then some .room else none
  | .eight => if (c == 1 && !taken) || (c == 0 && taken) then some .eight else none
  | .roomEight => if (c == 9 && !taken) || (c == 8 && taken) then some .roomEight else none
  | .carry => if (c == 2 && taken) || (c == 3 && !taken) then some .wrap else none
  | .other => none

def extend (xs : List Need) (need : Option Need) := match need with
  | none => xs | some n => if xs.contains n then xs else n::xs

def after (s : At) (w q : Nat) : At :=
  let (regs,flag) := operands s w
  ⟨q,regs,flag,extend s.needs (requirement s w q)⟩

def destinations : Succ → List Nat | .stop => [] | .one a => [a] | .two a b => [a,b]

def children (ws : Array Nat) (s : At) : Option (List At) := do
  let w ← ws[s.pc]?
  return (destinations (← succ s.pc w)).map (after s w)

-- Retain arbitrary loop counts. Deduplication supplies a finite invariant table, whose closure
-- the kernel checks separately. In particular, no backedge is removed or assumed to terminate.
def explore (ws : Array Nat) (dest : Nat) : Nat → List At → List At → Option (List At)
  | _, [], seen => some seen
  | 0, _::_, _ => none
  | n+1, s::todo, seen => do
    if seen.contains s then explore ws dest n todo seen
    else
      let next ← if s.pc == dest then some [] else children ws s
      explore ws dest n (next ++ todo) (s::seen)

def inconsistent (ns : List Need) := ns.contains .wrap && (ns.contains .room ||
  (ns.contains .ordered && ns.contains .widthFits) || (ns.contains .eight && ns.contains .roomEight))

def checked (ws : Array Nat) (dest : Nat) (enc : Bool) (table : List At) := table.contains (entry enc) &&
  table.all fun s => if s.pc == dest then inconsistent s.needs
    else (children ws s).any (fun xs => xs.all table.contains)

def certificate (ws : Array Nat) (dest : Nat) (enc : Bool) :=
  (explore ws dest (32*(ws.size+1)) [entry enc] []).any (checked ws dest enc)

def holds (cur len width : Word) : Need → Prop
  | .ordered => cur ≤ len
  | .widthFits => width ≤ len-cur
  | .room => if cur ≤ len then width ≤ len-cur else False
  | .eight => width = 8
  | .roomEight => if cur ≤ len then (7 : Word) < len-cur else False
  | .wrap => arithTaken .add cur.toNat width.toNat = true

theorem carryOperands (cur width : Word) : arithTaken .add cur.toNat width.toNat =
    coreOverflow .add cur.toNat width.toNat ∧ arithTaken .add width.toNat cur.toNat =
    coreOverflow .add cur.toNat width.toNat := by
  constructor
  · exact arithmeticSelection .add cur width
  · rw [arithmeticSelection .add width cur]; simp [coreOverflow,Nat.add_comm]

inductive Run (ws : Array Nat) (dest : Nat) (enc : Bool) (cur len width : Word) : At → Prop where
  | entry_ : Run ws dest enc cur len width (entry enc)
  | step (past : Run ws dest enc cur len width s) (before : s.pc ≠ dest)
      (word : ws[s.pc]? = some w) (decode : succ s.pc w = some kids)
      (edge : q ∈ destinations kids) (taken : ∀ n ∈ requirement s w q, holds cur len width n) :
      Run ws dest enc cur len width (after s w q)

theorem member {table} (ok : checked ws dest enc table = true) (h : Run ws dest enc cur len width s) :
    s ∈ table ∧ ∀ c ∈ s.needs, holds cur len width c := by
  obtain ⟨first,closed⟩ := Bool.and_eq_true_iff.mp ok
  induction h with
  | entry_ => exact ⟨List.contains_iff_mem.mp first,by simp [entry]⟩
  | @step s w kids q _ before word decode edge taken ih =>
    have state := List.all_eq_true.mp closed s ih.1
    simp [before,children,word,decode,List.all_map] at state
    refine ⟨state q edge,?_⟩
    intro c hc
    change c ∈ extend s.needs (requirement s w q) at hc
    cases hn : requirement s w q with
    | none => exact ih.2 _ (by simpa [extend,hn] using hc)
    | some gate =>
      have thisOne : holds cur len width gate := taken gate (by simp [hn])
      simp only [extend,hn] at hc
      split at hc
      · exact ih.2 _ hc
      · rcases List.mem_cons.mp hc with rfl|prev
        · exact thisOne
        · exact ih.2 _ prev

theorem contradictionOfNeeds (cur len width : Word) (conflict : inconsistent ns = true)
    (h : ∀ g ∈ ns, holds cur len width g) : False := by
  simp [inconsistent] at conflict
  have wrapping := h .wrap conflict.1
  change arithTaken .add cur.toNat width.toNat = true at wrapping
  rw [(carryOperands cur width).1] at wrapping
  change decide (2^64 ≤ cur.toNat+width.toNat) = true at wrapping
  have actual := of_decide_eq_true wrapping
  have bound := len.isLt
  have room (a : cur ≤ len) (b : width ≤ len-cur) : False := by
    have exactSub := BitVec.toNat_sub_of_le a
    have : width.toNat ≤ (len-cur).toNat := b
    omega
  rcases conflict.2 with (combined|⟨ord,rem⟩)|⟨eight,room8⟩
  · have m := h .room combined
    simp only [holds] at m; split at m <;> first | contradiction | exact room (by assumption) m
  · exact room (h .ordered ord) (h .widthFits rem)
  · have n : width = 8 := h .eight eight
    have m := h .roomEight room8
    simp only [holds] at m; split at m <;> try contradiction
    apply room (by assumption)
    rw [n]
    exact m

theorem fromEntry (ok : certificate ws dest enc = true) (h : Run ws dest enc cur len width s) :
    s.pc ≠ dest := by
  cases gen : explore ws dest (32*(ws.size+1)) [entry enc] [] with
  | none => simp [certificate,gen] at ok
  | some table =>
    have cert : checked ws dest enc table = true := by simpa [certificate,gen] using ok
    obtain ⟨mem,truth⟩ := member cert h
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 s mem
    intro endAt
    exact contradictionOfNeeds cur len width (by simpa [endAt] using row) truth

end Norito.Native.Diagnostics.WordWindows
