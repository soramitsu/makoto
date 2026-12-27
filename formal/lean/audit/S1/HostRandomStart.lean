import HostRandomReady
import DataStaticStep

/-! Discharge the incoming model and ticket premises for a parameterless
    frame that initializes local zero with an arbitrary number of zero
    bytes before the first random call. No execution of the host occurs
    in the check. -/
namespace Makoto.S1.HostLive.RandomReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def setup (n : Nat) : StmtKind := .Let 0 (.Repeat (.Const (.Int "0" .U8)) n)

def start (p : Schema.Program) (f : Func) (n : Nat) (k : StmtKind) : Bool :=
  f.params.isEmpty && slotKinds 0 f.locals && decide (0 < f.locals.length) &&
    (Static.atomic p f (Static.begin f) (setup n)).any (fun st => check p f st k)

def blank (f : Func) : Store := ⟨List.replicate f.locals.length empty,[],[]⟩
def zeros (n : Nat) : Full.Value := .node .array (List.replicate n (number 0 .U8))
def seeded (f : Func) (n : Nat) : Store :=
  ⟨zeros n :: List.replicate (f.locals.length - 1) empty,[],[]⟩

variable {p : Schema.Program} {f : Func} {st : Static.St} {k : StmtKind} {n : Nat}

private theorem fresh (noArgs : f.params = []) :
    Static.Models p f (Static.begin f) (blank f) := by
  constructor
  · simp [blank]
  · intro l v d atSlot _
    have eq := List.mem_of_getElem? atSlot
    simp [blank] at eq
    rw [eq.2]
    exact .gap rfl
  · intro l v path x ready
    simp [Static.St.isWhole,Static.begin,noArgs,List.getElem?_replicate] at ready
    split at ready <;> contradiction
  · intro l v _ atSlot
    have eq := List.mem_of_getElem? atSlot
    simp [blank] at eq
    rw [eq.2]
    exact Full.noHole
  all_goals simp [Static.begin]

private theorem entry (noArgs : f.params = []) (kinds : slotKinds 0 f.locals = true) :
    Full.init p f [] = some (blank f) := by
  have typed : Full.typed p f (blank f) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨by simp [blank],Static.zipAll.mpr ?_⟩
    intro i v d atSlot _
    have eq := List.mem_of_getElem? atSlot
    simp [blank] at eq
    rw [eq.2]
    rfl
  have owners : (blank f).inventory = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro v elem
    simp [blank] at elem
    rw [elem.2]
    exact Full.noHole
  unfold blank at typed owners
  simp [Full.init,noArgs,kinds,guard,typed,owners,blank]

private theorem execute (space : 0 < f.locals.length) :
    Full.perform f (blank f) (setup n) = .ok {data := seeded f n} := by
  have got : readOperand (blank f) (.Const (.Int "0" .U8)) =
      some (number 0 .U8,blank f) := by cbv
  have live : (zeros n).live = true := by
    refine Static.liveNode.mpr ⟨by decide,?_⟩
    intro v elem
    simp at elem
    rw [elem.2]
    simp [number,Static.liveNode]
  have set : Full.assign (blank f) ⟨0,[]⟩ (zeros n) = some (seeded f n) := by
    simp only [Full.assign,blank,seeded,locate,Store.replace,resolve,live]
    obtain ⟨m,len⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt space)
    simp [len,List.replicate_succ,guard,Full.get,patch,Full.noHole]
  have calculated : compute (blank f) (.Repeat (.Const (.Int "0" .U8)) n) =
      .ok (zeros n,blank f) := by
    rw [compute,got]
    simp only [must,bind,Except.bind,number,Full.Value.owners,Kind.owns,
      List.flatMap_nil,List.append_nil,List.isEmpty_nil,Bool.true_or]
    rfl
  rw [setup,Full.perform,calculated]
  simp only [bind,Except.bind,set]
  rfl

/-- At the first call after this initialization, both the incoming model
    and ticket condition follow from the checked declaration and code. -/
theorem firstCall (ok : start p f n k = true) :
    Full.init p f [] = some (blank f) ∧
    Full.perform f (blank f) (setup n) = .ok {data := seeded f n} ∧
    ∃ st a, Static.atomic p f (Static.begin f) (setup n) = some st ∧
      Static.Models p f st (seeded f n) ∧ check p f st k = true ∧
      ticketSafe k (seeded f n) = true ∧
      prepare p f (seeded f n) k = some a ∧ a.op = .Random := by
  simp only [start,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨noArgs,kinds⟩,space⟩,st,atomic,checked⟩ := ok
  have run := execute (n := n) space
  have after := Static.atomicOk (fresh noArgs) atomic
  rw [run] at after
  have m : Static.Models p f st (seeded f n) := after.2.2
  have clear : ticketSafe k (seeded f n) = true := by
    unfold check at checked
    split at checked <;> first | rfl | contradiction
  obtain ⟨a,prepared,random⟩ := prepareOfCheck checked m clear
  exact ⟨entry noArgs kinds,run,st,a,atomic,m,checked,clear,prepared,random⟩

#print axioms firstCall
end Makoto.S1.HostLive.RandomReady
