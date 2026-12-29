import FrameHeapAssignment

/-! Acquire kernel arguments in their source order. Earlier arguments
    remain live even after being moved out of the caller, so allocating
    an address for a later snapshot must protect those arguments too. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Roots.save (r : Roots) : Slot → Roots
  | .shared a => {r with saved := a :: r.saved}
  | _ => r

inductive Acquire (r : Roots) (h : Heap) (s : File) :
    TArg → Heap → File → Slot → Prop where
  | value {o h' t y} (arg : Operand r h s o h' t y) : Acquire r h s (.value o) h' t y
  | shared {i h' t y} (arg : Operand r h s (.copy i) h' t y) : Acquire r h s (.shared i) h' t y
  | mutable {i : Nat} {x : Slot} {v} (hit : s[i]? = some x) (live : x.contents h = some v) :
      Acquire r h s (.mutable i) h (s.setIfInBounds i .uninit) x

inductive Bind : Roots → Heap → File → Nat → List TArg → Heap → File → List Slot →
    Cursor.Roots → Prop where
  | nil {r h s i} : Bind r h s i [] h s [] []
  | cons {r h s i arg h' t x args h'' u xs writes}
      (first : Acquire r h s arg h' t x)
      (rest : Bind (r.save x) h' t (i+1) args h'' u xs writes) :
      Bind r h s i (arg::args) h'' u (x::xs) (Cursor.record i arg writes)

variable {r : Roots} {h h' : Heap} {s t : File} {x y : Slot} {a : TArg}
    {args : List TArg} {xs : List Slot} {writes : Cursor.Roots} {i : Nat}

theorem protectedArgument (kept : Keeps (r.save x) h h') :
    Keeps r h h' ∧ x.read h' = x.read h := by
  cases x with
  | shared addr =>
    have saved : (r.save (.shared addr)).holds addr := Or.inl List.mem_cons_self
    refine ⟨⟨kept.1,?_⟩,by simp [Slot.read,kept.2 _ saved]⟩
    intro b live
    apply kept.2
    rcases live with localCopy | frameCopy
    · exact Or.inl (List.mem_cons_of_mem _ localCopy)
    exact Or.inr frameCopy
  | borrowed => exact ⟨kept,by simp [Slot.read,kept.1]⟩
  | _ => exact ⟨kept,rfl⟩

theorem acquireSlot (arg : Acquire r h s a h' t y) :
    Keeps r h h' ∧ ∃ z, y.read h' = .live z ∧
      Storage.acquire (cells h s) a = some (z,cells h' t) := by
  cases arg with
  | value src => exact operandSlot src
  | shared src => exact operandSlot src
  | mutable hit live =>
    obtain ⟨_,ok,_⟩ := contents live
    refine ⟨Keeps.same,_,ok,?_⟩
    rw [Storage.acquire,take,found hit ok]
    simp [cells,Slot.read]

theorem bindSlots (ok : Bind r h s i args h' t xs writes) :
    Keeps r h h' ∧ ∃ ls : List Live, xs.map (Slot.read h') = ls.map Cell.live ∧
      Storage.bind (cells h s) i args = some ⟨ls,cells h' t,writes⟩ := by
  induction ok with
  | nil => exact ⟨Keeps.same,[],rfl,rfl⟩
  | cons first _ ih =>
    obtain ⟨safe,z,live,one⟩ := acquireSlot first
    obtain ⟨kept,ls,rest,ran⟩ := ih
    obtain ⟨safe',same⟩ := protectedArgument kept
    exact ⟨safe.trans safe',z::ls,by simp [same,live,rest],by simp [Storage.bind,one,ran]⟩

def enter (f : TypedFn) (params : List Slot) (pending : Option Cursor.Pending) : Frame :=
  ⟨(params ++ List.replicate (f.locals.length - params.length) Slot.uninit).toArray,
    [.block f.body 0],⟨params.length,pending⟩⟩

theorem child {ls : List Live} (f : TypedFn) (pending : Option Cursor.Pending)
    (live : xs.map (Slot.read h) = ls.map Cell.live) :
    Frame.read h (enter f xs pending) = fresh f ls pending := by
  have len : xs.length = ls.length := by simpa using congrArg List.length live
  simp [Frame.read,enter,fresh,resize,cells,len,live,Slot.read]

variable {p : Program} {id n d : Nat} {k : List Cursor.Cursor}
    {l : Cursor.Link} {f : TypedFn}

theorem call (target : p id = some f) (arity : args.length = f.signature.params.length)
    (made : Bind r h s 0 args h' t xs writes) (size : xs.length ≤ f.locals.length)
    (space : r.stack.length + 1 < maxDepth) :
    Storage.statement p n (cells h s) k l (r.stack.map (Frame.read h)) (.call d id args) =
      some (.active n (Frame.read h' (enter f xs (some ⟨d,writes⟩)) ::
        ⟨cells h' t,k,l⟩ :: r.stack.map (Frame.read h'))) := by
  obtain ⟨kept,ls,live,built⟩ := bindSlots made
  have len : xs.length = ls.length := by simpa using congrArg List.length live
  rw [len] at size
  simp [Storage.statement,target,arity,built,size,space,kept.stack,guard,child f _ live]

run_cmd do
  checkNativeProofAxioms ``protectedArgument
  checkNativeProofAxioms ``bindSlots
  checkNativeProofAxioms ``call

end NativeProof.Frames.Storage.Memory
