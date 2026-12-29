import FrameHeapExecution
import FrameSlotHistory

/-! The address-based driver retains the heap throughout the run,
    including call setup, suspended frames, loops and sparse returns.
    Projecting the heap once at each transition gives a tagged history. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeRefinement

structure World where
  heap : Heap
  state : State

def World.read (x : World) : Machine := x.state.read x.heap

def active (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Frame) : World :=
  ⟨h,.active n (⟨s,k,l⟩ :: rest)⟩

inductive Move (p : Program) : World → World → Prop where
  | block {h n s k l rest stmts} :
      Move p (active h n s (.block stmts stmts.length :: k) l rest) (active h n s k l rest)
  | instruction {h n s k l rest} {stmts : List TStmt} {pc : Nat} {a m saved h' out}
      (atPC : stmts[pc]? = some a) (charged : RuntimeEntry.step n maxSteps = some m)
      (executed : Execute p h m s (.block stmts (pc+1) :: k) l ⟨rest,saved⟩ a h' out) :
      Move p (active h n s (.block stmts pc :: k) l rest) ⟨h',out⟩
  | top {h n s k l rest head cond body m}
      (charged : RuntimeEntry.step n maxSteps = some m) :
      Move p (active h n s (.loop head cond body .top :: k) l rest)
        (active h m s (.block head 0 :: .loop head cond body .head :: k) l rest)
  | head {h n s k l rest pre cond body b}
      (test : Cursor.flag (values h s) cond = some b) :
      Move p (active h n s (.loop pre cond body .head :: k) l rest)
        (active h n s (if b then .block body 0 :: .loop pre cond body .body :: k else k) l rest)
  | body {h n s k l rest head cond body} :
      Move p (active h n s (.loop head cond body .body :: k) l rest)
        (active h n s (.loop head cond body .top :: k) l rest)

variable {p : Program} {f : TypedFn} {x y : World} {calls : Calls}

theorem advance (ran : Move p x y) : Storage.next p x.read = some y.read := by
  cases ran with
  | instruction atPC charged executed =>
    have fit := (List.getElem?_eq_some_iff.mp atPC).choose
    simp [World.read,active,State.read,Storage.next,Frame.read,Nat.ne_of_lt fit,atPC,charged]
    exact dispatch executed
  | block => simp [World.read,active,State.read,Storage.next,Frame.read]
  | top charged => simp [World.read,active,State.read,Storage.next,Frame.read,charged]
  | @head _ _ _ _ _ _ _ _ _ b test =>
    cases b <;> simp [World.read,active,State.read,Storage.next,Frame.read,valuesRead,test]
  | body => rfl

def initial (h : Heap) (f : TypedFn) (args : List Value) : World :=
  ⟨h,.active 0 [enter f (args.map Slot.val) none]⟩

theorem initialRead (h : Heap) (f : TypedFn) (args : List Value) :
    (initial h f args).read = start f args := by
  have live : (args.map Slot.val).map (Slot.read h) =
      (args.map fun v => Live.mk .val v).map Cell.live := by
    simp [List.map_map,Function.comp_def,Slot.read]
  simp [World.read,initial,State.read,start,child f _ live]

def driver (p : Program) (f : TypedFn) : Driver World where
  initial c w n x := ∃ h, x = initial h f (params c w n)
  advance x y := x = y ∨ Move p x y
  finish x := ∃ n finals, x.state = .returned n (.flag true) finals

def project (p : Program) (f : TypedFn) : Storage.Projection (driver p f) p f where
  state := World.read
  start c w n x _ seen := by
    obtain ⟨h,rfl⟩ := seen
    exact initialRead h f _
  step x y ran := by
    rcases ran with rfl | moved
    · exact Or.inl rfl
    exact Or.inr (advance moved)
  finish x done := by
    obtain ⟨n,finals,yes⟩ := done
    exact ⟨n,cells x.heap finals,by rw [World.read,yes]; rfl⟩

def covered (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  observed (driver p f) (Admission.trim calls)

theorem history (yes : Terminates (driver p f) x) :
    Terminates (Storage.driver p f) x.read := by
  induction yes with
  | endAt done => exact .endAt ((project p f).finish _ done)
  | next edge _ ih => exact .next ((project p f).step _ _ edge) ih

theorem tagged (seen : covered p f calls) : Storage.covered p f calls := by
  intro c w n yes
  obtain ⟨x,init,done⟩ := seen _ _ _ yes
  exact ⟨x.read,(project p f).start _ _ _ _ yes.1 init,history done⟩

theorem agrees (seen : covered p f calls) : Cursor.agrees p f calls :=
  Storage.agrees (tagged seen)

run_cmd do
  checkNativeProofAxioms ``advance
  checkNativeProofAxioms ``initialRead
  checkNativeProofAxioms ``project
  checkNativeProofAxioms ``tagged
  checkNativeProofAxioms ``agrees

end NativeProof.Frames.Storage.Memory
