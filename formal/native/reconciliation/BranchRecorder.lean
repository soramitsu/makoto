import BranchWire

/-! Projection of the passive branch recorder. The enum has more constructors
than the recorder admits. The switch default and a failed fputc stop the
recording. A PC is supplied separately by the opening bank or step packet. -/
namespace NiuePay.BranchRecorder
open BranchHelper BranchWire
open Trajectory.Dispatch (Origin)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

inductive Arm where
  | call | indirectCall | eret | debug | ret | direct | indirect | exception | fail | reset | unknown
  deriving DecidableEq

def Arm.name : Arm → String
  | .call => "zBranchType_DIRCALL"
  | .indirectCall => "zBranchType_INDCALL"
  | .eret => "zBranchType_ERET"
  | .debug => "zBranchType_DBGEXIT"
  | .ret => "zBranchType_RET"
  | .direct => "zBranchType_DIR"
  | .indirect => "zBranchType_INDIR"
  | .exception => "zBranchType_EXCEPTION"
  | .fail => "zBranchType_TMFAIL"
  | .reset => "zBranchType_RESET"
  | .unknown => "zBranchType_UNKNOWN"

def enumTokens :=
  ["enum","zBranchType","{"] ++
    ([Arm.call,.indirectCall,.eret,.debug,.ret,.direct,.indirect,.exception,.fail,.reset,.unknown].map
      Arm.name).intersperse "," ++ ["}",";"]

inductive Flag where
  | taken | previous | last
  deriving DecidableEq

def Flag.name : Flag → String
  | .taken => "z__BranchTaken"
  | .previous => "zSPESamplePreviousBranchAddressValid"
  | .last => "z__last_branch_valid"

structure Code where
  cases : List (Arm × Nat)
  fields : List (Flag × Nat)
  deriving DecidableEq

def body (c : Code) : List String :=
  ["static","void","observe_cut","(","void",")","{","int","kind",";",
    "switch","(","zBranchtypetaken",")","{"] ++
  c.cases.flatMap (fun (k,i) => ["case",k.name,":","kind","=",toString i,";","break",";"]) ++
  ["default",":","require_ok","(","false",",","\"unexpected branch kind\"",")",";",
    "return",";","}","int","event","=","kind"] ++
  c.fields.flatMap (fun (f,n) => ["|","(",f.name,"<<",toString n,")"]) ++
  [";","require_ok","(","fputc","(","event",",","branch_stream",")","!=","EOF",",",
    "\"write branch sample\"",")",";","}"]

def format : Code :=
  ⟨[(.call,0),(.direct,1),(.ret,2),(.reset,3),(.unknown,4)],
    [(.taken,3),(.previous,4),(.last,5)]⟩

def read (decl tokens : List String) : Option Code :=
  if decl = enumTokens ∧ tokens = body format then some format else none

theorem decoded {decl tokens : List String} {c : Code} (ok : read decl tokens = some c) :
    decl = enumTokens ∧ tokens = body c ∧ c = format := by
  unfold read at ok
  split at ok
  · rename_i both
    cases ok
    exact ⟨both.1,both.2,rfl⟩
  · contradiction

def kind : Kind → Arm
  | .call => .call
  | .direct => .direct
  | .ret => .ret
  | .reset => .reset
  | .unknown => .unknown

def load (t p l : Bool) : Flag → Bool
  | .taken => t
  | .previous => p
  | .last => l

def select (a : Arm) : List (Arm × Nat) → Option Nat
  | [] => none
  | (b,n)::tail => if a = b then some n else select a tail

def event (c : Code) (a : Arm) (t p l : Bool) : Option Nat := do
  let i ← select a c.cases
  return c.fields.foldl (fun n f => n ||| ((load t p l f.1).toNat <<< f.2)) i

def cut (c : Code) (h : State) (written : Bool) : Option Sample := do
  let b ← event c (kind h.kind) h.taken h.previousValid h.lastValid
  guard written
  return (h.pc,b % 256)

variable {decl tokens : List String} {c : Code}

theorem defaultCase (ok : read decl tokens = some c) (a : Arm) (t p l : Bool) :
    event c a t p l = none ↔ ∀ k, a ≠ kind k := by
  rw [(decoded ok).2.2]
  cases a <;> constructor
  all_goals solve
    | exact fun _ => rfl
    | intro h k; cases k <;> decide
    | intro h; cases h
    | intro h; first
      | exact absurd rfl (h .call)
      | exact absurd rfl (h .direct)
      | exact absurd rfl (h .ret)
      | exact absurd rfl (h .reset)
      | exact absurd rfl (h .unknown)

theorem emitted (ok : read decl tokens = some c) (h : State) :
    event c (kind h.kind) h.taken h.previousValid h.lastValid = some (pack h).2 ∧
    (pack h).2 < 64 := by
  refine ⟨?_,(inverse h).2⟩
  rw [(decoded ok).2.2]
  rcases h with ⟨pc,k,t,p,l⟩
  change event format (kind k) t p l =
    some (tag k + 8*t.toNat + 16*p.toNat + 32*l.toNat)
  cases k <;> cases t <;> cases p <;> cases l <;> decide +kernel

theorem write (ok : read decl tokens = some c) (h : State) (written : Bool) :
    cut c h written = if written then some (pack h) else none := by
  obtain ⟨ev,lt⟩ := emitted ok h
  unfold cut
  rw [ev]
  have small := Nat.mod_eq_of_lt (show (pack h).2 < 256 by omega)
  cases written
  · rfl
  · change some (h.pc, (pack h).2 % 256) = some (pack h)
    rw [small]
    rfl

def save (c : Code) : List State → List Bool → Option (List Sample)
  | [], [] => some []
  | h::hs, w::ws => do
    let r ← cut c h w
    let rs ← save c hs ws
    return r::rs
  | _, _ => none

theorem complete (ok : read decl tokens = some c) (hs : List State) (writes : List Bool)
    (rows : List Sample) :
    save c hs writes = some rows ↔
      writes = List.replicate hs.length true ∧ readAll rows = some hs := by
  rw [exactStream]
  induction hs generalizing writes rows with
  | nil => cases writes <;> simp [save,eq_comm]
  | cons h hs ih =>
    cases writes with
    | nil => simp [save,List.replicate_succ]
    | cons w ws =>
      cases w with
      | false => simp [save,write ok,List.replicate_succ]
      | true =>
        change (do
          let r ← cut c h true
          let rs ← save c hs ws
          pure (r :: rs)) = some rows ↔ _
        rw [write ok h true]
        change (save c hs ws).bind (fun rs => some (pack h :: rs)) = some rows ↔ _
        rw [Option.bind_eq_some_iff]
        simp [ih,List.replicate_succ]
        constructor
        · rintro ⟨_,⟨yes,rfl⟩,rfl⟩
          exact ⟨yes,rfl⟩
        · rintro ⟨yes,rfl⟩
          exact ⟨_,⟨yes,rfl⟩,rfl⟩

theorem monitored (ok : read decl tokens = some c) (m : Model) (a : Origin)
    (l d : Trajectory.Flat.State → Bool) (n : Nat) (s : Trajectory.Flat.State) (h : State)
    (rows : List Sample) :
    (∃ hs writes, observe m a l d n s h = some hs ∧ save c hs writes = some rows) ↔
      accepts m a l d n s h rows = true := by
  cases seen : observe m a l d n s h with
  | none => simp [seen,accepts]
  | some hs =>
    rw [unique seen]
    simp only [complete ok,exactStream,Option.some.injEq]
    constructor
    · rintro ⟨_,_,rfl,_,rfl⟩; rfl
    · rintro rfl; exact ⟨hs,_,rfl,rfl,rfl⟩

#print axioms decoded
#print axioms defaultCase
#print axioms emitted
#print axioms write
#print axioms complete
#print axioms monitored
end NiuePay.BranchRecorder
