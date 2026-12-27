import EchoSharedEntry
import Switch

/-! Echo main sites 12–24 in the address-free frame. Constructors
    supply the cell handles. This replays the *moved* optional values,
    both switch binders, ordinary Let moves and denial cleanup. -/
namespace Makoto.S1.EchoShared.Allocation
open SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The two windows differ by five slots. Install an allocation reply
    at b+1. On success bind at b+3, then move through b+2 to b+4. -/
def stage (o : Heap.Oracle) (n b site last : Nat) (s : LocalFrame) (h : Handle) :
    Option (Nat × Bool × LocalFrame) := do
  guard ([b,b+1,b+2,b+3,b+4].all fun i => (s i).isNone)
  let (cell,t) ← operand (setSlot s b (some (raw h))) (.move b)
  let some (.allocated value,k) := Heap.run o n (.sharedTryNew cell) | none
  let src := Operand.move (b+1)
  let (option,u) ← operand (setSlot t (b+1) (some (.optional (value.map Value.shared)))) src
  let bind := Switch.Pattern.bind 1 [some (b+3)]
  if Switch.acceptsPattern bind option then
    let v ← Switch.install src bind option u
    let w ← (execute ⟨10,site⟩ v (.bind (b+2) (.use (.move (b+3))))).toOption
    let z ← (execute ⟨10,last⟩ w (.bind (b+4) (.use (.move (b+2))))).toOption
    return (k,true,z)
  else
    guard (Switch.acceptsPattern .none option)
    return (k,false,← Switch.install src .none option u)

variable {s : LocalFrame} {j : Nat}

private theorem takeSlot (x : V) (empty : s j = none)
    (allowed : x.allowed .read = true) (move : x.mustCopy = false) :
    operand (setSlot s j (some x)) (.move j) = some (x,s) := by
  have restore : setSlot (setSlot s j (some x)) j none = s := by
    funext i
    by_cases eq : i = j <;> simp [setSlot,eq,empty]
  have here : setSlot s j (some x) j = some x := if_pos rfl
  simp [operand,readSlot,here,guard,allowed,move,restore]

private theorem bindSlot (x : V) (b : Nat) (empty : s (b+3) = none) :
    Switch.install (.move (b+1)) (.bind 1 [some (b+3)]) (.optional (some x)) s =
      some (setSlot s (b+3) (some x)) := by
  rw [Switch.install,if_neg (by simp [Switch.targets]),Switch.targets,Switch.fields,Switch.bindFields]
  refine (if_neg ?_).trans rfl
  change ¬ (some (b+3) ∈ ([] : List (Option Nat)) ∨
    (match s (b+3) with | none => true | some old => old.allowed .copy) = false)
  simp [empty]

private theorem moveLet (h : Handle) (dest site : Nat) (empty : s j = none) :
    (execute ⟨10,site⟩ (setSlot s j (some (wrapped h))) (.bind dest (.use (.move j)))).toOption =
      some (setSlot s dest (some (wrapped h))) := by
  have take := takeSlot (wrapped h) empty (by cases h with | mk _ kind _ => cases kind <;> rfl) rfl
  simp [execute,eval,need,take]
  rfl

theorem stageOk (o : Heap.Oracle) (n b site last : Nat) (h : Handle)
    (one : s b = none) (two : s (b+1) = none) (three : s (b+2) = none)
    (four : s (b+3) = none) (five : s (b+4) = none) :
    stage o n b site last s h =
      some (n+1,o n,if o n then setSlot s (b+4) (some (wrapped h)) else s) := by
  have read : (raw h).allowed .read = true := by cases h with | mk _ kind _ => cases kind <;> rfl
  have move : (raw h).mustCopy = false := by cases h with | mk _ kind _ => cases kind <;> rfl
  have present := takeSlot (.optional (some (wrapped h))) two
    (by cases h with | mk _ kind _ => cases kind <;> rfl) rfl
  have denied := takeSlot (.optional none) two rfl rfl
  cases answer : o n
  · simp only [stage,List.all_cons,List.all_nil,one,two,three,four,five,Option.isNone_none,
      Bool.and_true,guard,if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
      takeSlot _ one read move,Heap.run,answer,Bool.false_eq_true,if_false,Option.map_none,denied]
    rfl
  · simp only [stage,List.all_cons,List.all_nil,one,two,three,four,five,Option.isNone_none,
      Bool.and_true,guard,if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
      takeSlot _ one read move,Heap.run,answer,Option.map_some,← show wrapped h = Value.shared (raw h) from rfl,
      present]
    simp only [Switch.acceptsPattern,Value.tag,Option.isSome_some,if_true,beq_self_eq_true,
      bindSlot _ b four,Option.bind_some,moveLet h _ _ four,moveLet h _ _ three]

def zeroStats : V := .record 1 [.num .u64 0,.num .u64 0]

def replay (o : Heap.Oracle) (n : Nat) (s : LocalFrame) (m a : Handle) :
    Option (Nat × Option Nat × LocalFrame) := do
  let (stats,t) ← operand s (.move 7)
  guard (stats.same zeroStats)
  let (i,yes,u) ← stage o n 8 15 17 t m
  if !yes then return (i,some 2,u)
  let (_,v) ← operand u (.const (.num .u64 0))
  let (k,ok,w) ← stage o i 13 21 24 v a
  if !ok then return (k,some 2,← dropPlace w ⟨12,[]⟩)
  return (k,none,w)

def Vacant (s : LocalFrame) := ∀ i, 7 ≤ i → i ≤ 17 → s i = none

theorem agrees (clear : Vacant s) (m a : Handle) (o : Heap.Oracle) (n : Nat) :
    replay o n (setSlot s 7 (some zeroStats)) m a = build o n s m a := by
  rw [setupValues m a o n (clear 12 (by decide) (by decide)) (clear 17 (by decide) (by decide))]
  let t := setSlot s 12 (some (wrapped m))
  have one := stageOk (s := s) o n 8 15 17 m
    (clear _ (by decide) (by decide)) (clear _ (by decide) (by decide))
    (clear _ (by decide) (by decide)) (clear _ (by decide) (by decide))
    (clear _ (by decide) (by decide))
  have vacant : ∀ i, 13 ≤ i → i ≤ 17 → t i = none := by
    intro i lo hi
    exact (slot_frame _ _ (by omega)).trans (clear i (by omega) hi)
  have two := stageOk (s := t) o (n+1) 13 21 24 a
    (vacant _ (by decide) (by decide)) (vacant _ (by decide) (by decide))
    (vacant _ (by decide) (by decide)) (vacant _ (by decide) (by decide))
    (vacant _ (by decide) (by decide))
  have released := dropped (s := t) (i := 12) (h := m) (if_pos rfl)
  have reset : setSlot t 12 none = s := by
    funext i
    by_cases eq : i = 12 <;> simp [t,setSlot,eq,clear 12 (by decide) (by decide)]
  rw [reset] at released
  have input := takeSlot zeroStats (clear 7 (by decide) (by decide)) rfl rfl
  have zero : operand t (.const (.num .u64 0)) = some (.num .u64 0,t) := rfl
  cases first : o n <;> cases second : o (n+1) <;>
    simp [replay,input,Value.same_iff,guard,one,first,second,result,install,← show t = setSlot s 12 (some (wrapped m)) from rfl,
      zero,two,released]

/-- Bind the concrete binders and denial arms to the eight extracted
    instructions and both prior setup projections. -/
theorem fromBytes {bs : List UInt8} (ok : verify bs = true)
    (clear : Vacant s) (i j tag : Nat) (o : Heap.Oracle) (n : Nat) :
    let m := mutexHandle i
    let a := counter j tag
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧ extract p = some (setup,launch) ∧
      run o m a setup n [] = some (outcome o n m a) ∧
      replay o n (setSlot s 7 (some zeroStats)) m a = some (result o n s m a) := by
  obtain ⟨p,read,accepted⟩ := (Option.any_eq_true ..).mp ok
  rw [EchoLock.decodeExact] at read
  refine ⟨p,Raw.uniqueAt read,of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2,
    setupResult _ _ _ _,?_⟩
  rw [agrees clear]
  exact setupValues _ _ _ _ (clear _ (by decide) (by decide)) (clear _ (by decide) (by decide))

#print axioms stageOk
#print axioms agrees
#print axioms fromBytes
end Makoto.S1.EchoShared.Allocation
