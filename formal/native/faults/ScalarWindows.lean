import Decisions

namespace Norito.Native.Diagnostics.ScalarWindows
open Norito.Native.Diagnostics

inductive Succ | stop | one (next : Nat) | two (a b : Nat) deriving DecidableEq, Repr

/-- Direct calls may return at the following word. Unknown control instructions fail closed. -/
def succ (pc w : Nat) : Option Succ := do
  if w == 0xd65f03c0 then return .stop
  if w >>> 26 == 5 then return .one (← relative pc (bits w 0 26) 26 1)
  if w >>> 26 == 37 then return .one (pc+1)
  if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 then
    return .two (pc+1) (← relative pc (bits w 5 19) 19 1)
  guard (bits w 25 4 != 10 && bits w 25 4 != 11)
  return .one (pc+1)

inductive Trace (code : Array Nat) (dest : Nat) : Nat → List Nat → Prop where
  | endAt : Trace code dest dest [dest]
  | hop (notAt : pc ≠ dest) (word : code[pc]? = some w) (decoded : succ pc w = some edges)
      (edge : match edges with | .stop => False | .one to_ => q = to_ | .two a b => q = a ∨ q = b)
      (tail : Trace code dest q rest) : Trace code dest pc (pc::rest)

def paths (code : Array Nat) (dest : Nat) (fuel pc : Nat) : Option (List (List Nat)) := do
  if pc == dest then return [[dest]]
  match fuel with
  | 0 => none
  | n+1 =>
    match ← succ pc (← code[pc]?) with
    | .stop => return []
    | .one q => return (← paths code dest n q).map (pc::·)
    | .two a b => return ((← paths code dest n a) ++ (← paths code dest n b)).map (pc::·)

theorem pathsComplete {code dest pc trace rs} (h : Trace code dest pc trace)
    (checked : paths code dest fuel pc = some rs) : trace ∈ rs := by
  induction h generalizing fuel rs with
  | endAt => cases fuel <;> simp [paths] at checked <;> subst rs <;> simp
  | @hop pc w edges q rest away word dec edge tail ih =>
    cases fuel with
    | zero => simp [paths,away] at checked
    | succ n =>
      cases edges with
      | stop => contradiction
      | one to_ =>
        subst q
        cases sub : paths code dest n to_ <;> simp [paths,away,word,dec,sub] at checked
        subst rs; exact List.mem_map_of_mem (ih sub)
      | two a b =>
        cases l : paths code dest n a <;> cases r : paths code dest n b <;>
          simp [paths,away,word,dec,l,r] at checked
        subst rs
        rcases edge with rfl | rfl
        · exact List.mem_append_left _ (List.mem_map_of_mem (ih l))
        · exact List.mem_append_right _ (List.mem_map_of_mem (ih r))

inductive Value | unknown | descriptor | encoder | cursor | extent | remainder deriving DecidableEq, Inhabited
inductive Flags | other | ordered | room | carry deriving DecidableEq

structure Registers where
  x : Array Value
  vectorDescriptor : Bool := false
  stackDescriptor : Bool := false
  flags : Flags := .other

def initial (encoder : Bool) : Registers :=
  let xs := Array.replicate 32 Value.unknown
  ⟨(xs.set! 0 (if encoder then .encoder else .descriptor)).set! 1
        (if encoder then .descriptor else .cursor),false,false,.other⟩

def assign (s : Registers) (reg : Nat) (v : Value) := {s with x := s.x.set! reg v}

inductive Condition | room | carry deriving DecidableEq, Repr

/-- Symbolically project GPR operands, flags and the one pair of vector descriptor spills.
    Unrelated branches may take either edge. Only a taken B.HS records the decoded C flag. -/
def project (s : Registers) (pc word next : Nat) : Option (Registers × List Condition) := do
  let d := bits word 0 5
  let n := bits word 5 5
  let m := bits word 16 5
  if word &&& 0xff000010 == 0x54000000 then
    let dst ← relative pc (bits word 5 19) 19 1
    let used := if next == dst && bits word 0 4 == 2 then match s.flags with
      | .room => [.room] | .carry => [.carry] | _ => [] else []
    return (s,used)
  if word &&& 0x7e000000 == 0x34000000 then return (s,[])
  if word &&& 0xffe0ffe0 == 0xaa0003e0 then return (assign s d s.x[m]!,[])
  if word &&& 0xffc00000 == 0xf9400000 then
    let field := bits word 10 12
    let value : Value := if field == 1 && (s.x[n]! == .descriptor || (n == 31 && s.stackDescriptor)) then .extent
      else if field == 2 && s.x[n]! == .encoder then .cursor else .unknown
    return (assign s d value,[])
  if word &&& 0xfffffc1f == 0x3dc00000 then return ({s with vectorDescriptor := s.x[n]! == .descriptor},[])
  if word == 0x3d8003e0 then return ({s with stackDescriptor := s.vectorDescriptor},[])
  if word &&& 0xffe0fc00 == 0xeb000000 then
    let known := s.x[n]! == .extent && s.x[m]! == .cursor
    return ({assign s d (if known then .remainder else .unknown) with flags := if known then .ordered else .other},[])
  if word &&& 0xfffffc1f == 0xfa442800 then
    return ({s with flags := if s.flags == .ordered && s.x[n]! == .remainder then .room else .other},[])
  if word &&& 0xfffffc1f == 0xb100101f then
    return ({s with flags := if s.x[n]! == .cursor then .carry else .other},[])
  -- The fixed paths only use these ordinary instructions. Width or addressing-mode changes
  -- force a new review. In particular, no output store here updates the descriptor or SP.
  if [0x39406008,0x39406009,0x53107c48,0x53107c4a,0x12155049,0x1215504b,0x529b000a,
      0x529b000c,0xd2800008,0xb9400009,0x8b09014a,0x8b010108,0x53087c4b,0x53087c49,
      0x910003fd,0x910083fd,0x910043fd].contains word then return (assign s d .unknown,[])
  if [0x7100411f,0x7100415f,0x6b0a013f,0x6b0c017f,0x7100093f,0x7100085f].contains word then
    return ({s with flags := .other},[])
  if [0xa9bf7bfd,0xd100c3ff,0xd10083ff].contains word then return ({s with stackDescriptor := false},[])
  if [0x39000142,0x3900054b,0x39000948,0x39000d5f,0x39000102,0x39000509,0x3900090a,
      0x39000d1f,0xb8216902,0xb8216903,0xa9014ff4,0xa9027bfd,0xa9017bfd].contains word then return (s,[])
  none

def conditions (ws : Array Nat) (s : Registers) : List Nat → Option (List Condition)
  | [] | [_] => some []
  | i::j::tail => do
    let (next,here) ← project s i (← ws[i]?) j
    return here ++ (← conditions ws next (j::tail))

def check (ws : Array Nat) (dest : Nat) (encoder : Bool) := (paths ws dest (ws.size+1) 0).any fun rows =>
  !rows.isEmpty && rows.all (fun row => conditions ws (initial encoder) row == some [.room,.carry])

/-- SUBS length,cursor; CCMP remaining,#4,#0,HS computes unsigned room. CMN cursor,#4 sets
    carry on unsigned wrap. Both taken B.HS edges cannot occur in one ABI execution. -/
def holds (cursor len : Word) : Condition → Prop
  | .room => (if cursor ≤ len then (4 : Word) ≤ len-cursor else False)
  | .carry => arithTaken .add cursor.toNat 4 = true

theorem impossible (cur len : Word) (room : holds cur len .room) : ¬holds cur len .carry := by
  have hs := arithmeticSelection .add cur (4 : Word)
  simp only [holds] at room ⊢
  split at room <;> try contradiction
  have bounded := len.isLt
  have sub := BitVec.toNat_sub_of_le (by assumption : cur ≤ len)
  have enough : 4 ≤ (len-cur).toNat := room
  change arithTaken .add cur.toNat 4 = coreOverflow .add cur.toNat 4 at hs
  rw [hs]; simp [coreOverflow]; omega

theorem entrySafe {ws dest enc} (ok : check ws dest enc = true)
    (cur len : Word) (trace : Trace ws dest 0 row) :
    ¬ ∃ guards, conditions ws (initial enc) row = some guards ∧ ∀ b ∈ guards, holds cur len b := by
  cases hp : paths ws dest (ws.size+1) 0 with
  | none => simp [check,hp] at ok
  | some routes =>
    have inside := pathsComplete trace hp
    simp [check,hp] at ok
    have all := ok.2 row inside
    intro ⟨guards,reduced,allHold⟩
    simp [reduced] at all
    subst guards
    exact impossible cur len (allHold .room (by simp)) (allHold .carry (by simp))

end Norito.Native.Diagnostics.ScalarWindows
