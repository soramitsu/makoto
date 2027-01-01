import HostMixedPrinted

/-! Read the exact ordered object fields emitted by observers/goals.mkt.
    Preserve the digest strings as data. Checking their connection to
    the original statement and receipt remains a separate operation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

open NativeProof.CoreJson

structure Observed where
  key : Ukehi.Label
  digest : String
  text : String

structure Document where
  bodies : List (Nat × String)
  core : String
  definitions : String
  entry : Nat
  goals : List Observed
  package : String
  prelude : String
  rules : Nat

def Document.inventory (d : Document) : Ukehi.Inventory :=
  ⟨d.package,d.entry,d.rules,d.bodies,d.goals.map Observed.key⟩

def Document.printed (d : Document) := d.goals.map Observed.text

def hashForm (s : String) : Bool :=
  s.startsWith "sha256:" && s.length == 71 &&
    (s.drop 7).toString.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def readSlot : J → Option (Nat × String)
  | .obj [("id",.nat id),("name",.str item)] => some (id,item)
  | _ => none

def readGoal : J → Option Observed
  | .obj [("class",.str cls),("goal",.str digest),("id",.str id),
      ("item",.str item),("kind",.str kind),("text",.str text)] => do
    guard (hashForm digest)
    return ⟨⟨kind,item,id,cls⟩,digest,text⟩
  | _ => none

def document : J → Option Document
  | .obj [("bodies",.arr slots),("core",.str core),("definitions",.str defs),
      ("entry",.nat entry),("goals",.arr goals),("name",.str pkg),
      ("prelude",.str prelude),("rules",.nat rules)] => do
    guard (hashForm core && hashForm defs && hashForm prelude)
    return ⟨← slots.mapM readSlot,core,defs,entry,← goals.mapM readGoal,pkg,prelude,rules⟩
  | _ => none

/-- Use the same block split as RealGoals.lean. The audit cannot
    import that driver, which consumes generated source. -/
def packed : Nat → List UInt8 → Windows.CoreBytes.Bytes
  | 0,bs => Raw.packQuick bs
  | n+1,bs =>
    let k := bs.length / 2
    if k < 512 then Raw.packQuick bs else
    let first := packed n (bs.take k)
    let rest := packed n (bs.drop k)
    (first.1 + rest.1,first.2 + (rest.2 <<< (8 * first.1)))

theorem append (xs ys : List UInt8) :
    Raw.little xs + (Raw.little ys <<< (8 * xs.length)) = Raw.little (xs ++ ys) := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm (Raw.little ys)]
  induction xs with
  | nil => simp [Raw.little]
  | cons x xs ih =>
    simp only [List.cons_append,Raw.little,List.length_cons,Nat.pow_succ',← ih]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem packedEq (n : Nat) (bs : List UInt8) : packed n bs = Raw.pack bs := by
  induction n generalizing bs with
  | zero => exact Raw.packQuickEq bs
  | succ n ih =>
    simp only [packed]
    split
    · exact Raw.packQuickEq bs
    · simp only [ih,Raw.pack,append,← List.length_append,List.take_append_drop]

def decode (bytes : List UInt8) : Option Document := do
  let tree ← Raw.jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packed 24 bytes))
  document tree

abbrev Represents (bytes : List UInt8) := Windows.CoreBytes.Projected (Raw.pack bytes) document

theorem canonical {bytes : List UInt8} {d : Document} (ok : decode bytes = some d) :
    ∀ other, Represents bytes other ↔ other = d := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    packedEq] at ok
  obtain ⟨tree,_,_,exactBytes,read⟩ := ok
  have same : Represents bytes d := ⟨bytes.length+1,tree,exactBytes,read⟩
  exact fun _ => ⟨fun other => other.unique same,fun e => e.symm ▸ same⟩

theorem observedAt {d : Document} {i : Nat} {g : Observed} (pos : d.goals[i]? = some g) :
    d.inventory.goals[i]? = some g.key ∧ d.printed[i]? = some g.text := by
  simp [Document.inventory,Document.printed,pos]

#print axioms append
#print axioms packedEq
#print axioms canonical
#print axioms observedAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
