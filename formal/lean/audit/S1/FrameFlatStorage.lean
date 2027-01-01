import FrameFlatSimulation
import FrameVectorSlots

/-! The slots of toolchain/interp/int_state.mkt. A scalar stays in its slot.
    An array with elements is a block of the heap with a count of its
    holders. A copy adds a holder and copies nothing. An indexed write works
    in place when the block has one holder and otherwise in a new block. A
    lent argument leaves its slot. The host holds the arrays that it passed.
    The count of a block is not stored here. It is the number of holders,
    and the traces compare it with the count that the interpreter keeps. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory (Heap Slot File Roots owners Free Keeps Effect peek)
open Vector (Allocator)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- Who can hold a block besides the running frame. -/
def around (host : List Nat) (files : List File) : Roots :=
  ⟨files.map fun s => ⟨s,[],⟨0,none⟩⟩,host⟩

def held : Slot → Bool
  | .val _ | .shared _ | .borrowed _ => true
  | _ => false

/-- A copy of a local is the same block. -/
def fetch (s : File) : TOp → Option Slot
  | .copy i => do
    let x ← s[i]?
    guard (held x)
    return x
  | .bool b => some (.val (.flag b))
  | .number t n => some (.val (.number t n))

def keep (s : File) (d : Nat) (x : Slot) : Option File :=
  if d < s.size then some (s.setIfInBounds d x) else none

/-- A computed array gets a new block. An empty one has none. -/
def place (a : Allocator) (r : Roots) (h : Heap) (s : File) : Value → Heap × Slot
  | .words (x::xs) => (h.put (a.pick r s) (.words (x::xs)),.shared (a.pick r s))
  | v => (h,.val v)

def compute (a : Allocator) (r : Roots) (h : Heap) (s : File) : TExpr → Option (Heap × Slot)
  | .use o => (fetch s o).map fun x => (h,x)
  | .load ⟨i,none⟩ => (fetch s (.copy i)).map fun x => (h,x)
  | e => (Raw.value (Storage.Memory.values h s) e).map (place a r h s)

def exec (a : Allocator) (host : List Nat) (h : Heap) (files : List File) (s : File) :
    TStmt → Option (Heap × File)
  | .letv d e => do
    let (h',x) ← compute a (around host files) h s e
    let t ← keep s d x
    return (h',t)
  | .assign ⟨d,none⟩ o => do
    let x ← fetch s o
    let t ← keep s d x
    return (h,t)
  | .assign ⟨d,some j⟩ o => do
    let .number _ n ← o.typed (peek h s) | none
    let .number _ i ← peek h s j | none
    let x ← s[d]?
    let .words xs ← x.contents h | none
    guard (i < xs.length)
    let (h',y) ← Vector.modify a (around host files) h s (.words (xs.set i n)) x
    return (h',s.setIfInBounds d y)
  | .bounds d o pl => do
    let i ← Cursor.index (Storage.Memory.values h s) o
    let n ← Cursor.length (Storage.Memory.values h s) pl
    let v ← boundsValue i n
    let t ← keep s d (.val v)
    return (h,t)
  | _ => none

def lend (s : File) (k : Nat) : List TArg → Option (File × List Slot × Cursor.Roots)
  | [] => some (s,[],[])
  | arg :: args => do
    let x ← match arg with
      | .value o => fetch s o
      | .shared i | .mutable i => fetch s (.copy i)
    let t := match arg with
      | .mutable i => s.setIfInBounds i .uninit
      | _ => s
    let (u,xs,roots) ← lend t (k+1) args
    return (u,x::xs,Cursor.record k arg roots)

def fresh (n : Nat) (xs : List Slot) : File :=
  (xs ++ List.replicate (n - xs.length) Slot.uninit).toArray

def giveBack (finals caller : File) : Cursor.Roots → Option File
  | [] => some caller
  | (k,d) :: tail => do
    let x ← fetch finals (.copy k)
    let t ← keep caller d x
    giveBack (finals.setIfInBounds k .uninit) t tail

def blocks (a : Allocator) (host : List Nat) : Ops Heap File Slot where
  plain := exec a host
  test h s o := Cursor.flag (Storage.Memory.values h s) o
  fetch := fetch
  lend s := lend s 0
  fresh := fresh
  settle finals caller roots d x := do
    let t ← giveBack finals caller roots
    keep t d x

abbrev Stored := World Heap File Slot

/-! What a slot operation does to the values. -/

local notation "vals" => Storage.Memory.values

variable {a : Allocator} {r : Roots} {h h' : Heap} {s t : File} {files : List File}
    {host : List Nat} {x y : Slot} {v : Value} {o : TOp} {d i k n : Nat}

theorem heldValue (h : Heap) (x : Slot) : held x = true ↔ ∃ v, x.contents h = some v := by
  cases x <;> simp [held,Slot.contents]

theorem readValues (h : Heap) (s : File) (i : Nat) :
    read (vals h s) i = s[i]?.bind (Slot.contents h) := by
  simp only [RuntimeFrame.read,Storage.Memory.values,Array.getElem?_map]
  cases s[i]? <;> rfl

theorem peeked (h : Heap) (s : File) : read (vals h s) = peek h s :=
  funext (readValues h s)

/-- Both sides fail, or both succeed with related results. -/
inductive Both {α β : Type} (rel : α → β → Prop) : Option α → Option β → Prop where
  | none : Both rel none none
  | some {x : α} {y : β} (ok : rel x y) : Both rel (some x) (some y)

theorem Both.split {α β : Type} {rel : α → β → Prop} {p : Option α} {q : Option β}
    (both : Both rel p q) : (p = .none ∧ q = .none) ∨ ∃ x y, p = .some x ∧ q = .some y ∧ rel x y := by
  cases both with
  | none => exact .inl ⟨rfl,rfl⟩
  | some ok => exact .inr ⟨_,_,rfl,rfl,ok⟩

theorem fetched (h : Heap) (s : File) (o : TOp) :
    Both (fun x v => x.contents h = some v) (fetch s o) (o.typed (read (vals h s))) := by
  cases o with
  | bool | number => exact .some rfl
  | copy i =>
    show Both _ _ (read (vals h s) i)
    rw [readValues]
    simp only [fetch]
    cases s[i]? with
    | none => exact .none
    | some x => cases x <;> first | exact .none | exact .some rfl

theorem updated (h : Heap) (s : File) (d : Nat) (x : Slot) :
    vals h (s.setIfInBounds d x) = (vals h s).setIfInBounds d (x.contents h) :=
  Array.map_setIfInBounds

theorem kept (seen : x.contents h = some v) (s : File) (d : Nat) :
    Both (fun t u => vals h t = u) (keep s d x) (put (vals h s) d v) := by
  have size : (vals h s).size = s.size := by simp [Storage.Memory.values]
  by_cases fit : d < s.size
  · simp only [keep,put,size,fit,if_true]
    exact .some (by rw [updated,seen])
  · simp only [keep,put,size,fit,if_false]
    exact .none

/-- A write to a block that only the target slot may hold changes no
    other value of the frame. -/
theorem written (effect : Effect r s d h h') (y : Slot) :
    vals h' (s.setIfInBounds d y) = (vals h s).setIfInBounds d (y.contents h') := by
  rw [← Storage.Memory.valuesRead,effect.localFile,Storage.view,Array.map_setIfInBounds,
    Storage.Memory.slotValue,← Storage.Memory.valuesRead,Storage.view]

theorem writtenIn (effect : Effect r s d h h') (seen : y.contents h' = some v) :
    Both (fun t u => vals h' t = u) (keep s d y) (put (vals h s) d v) := by
  have size : (vals h s).size = s.size := by simp [Storage.Memory.values]
  by_cases fit : d < s.size
  · simp only [keep,put,size,fit,if_true]
    exact .some (by rw [written effect,seen])
  · simp only [keep,put,size,fit,if_false]
    exact .none

/-- The waiting frames keep their values. -/
theorem waiting (safe : Keeps (around host files) h h') (mem : s ∈ files) :
    vals h' s = vals h s := by
  have eq := List.map_inj_left.mp safe.stack ⟨s,[],⟨0,none⟩⟩ (List.mem_map.mpr ⟨s,mem,rfl⟩)
  have same : Storage.Memory.cells h' s = Storage.Memory.cells h s :=
    congrArg Storage.Activation.slots eq
  rw [← Storage.Memory.valuesRead,same,Storage.Memory.valuesRead]

theorem placed (a : Allocator) (r : Roots) (h : Heap) (s : File) (v : Value) (d : Nat) :
    Effect r s d h (place a r h s v).1 ∧ (place a r h s v).2.contents (place a r h s v).1 = some v := by
  cases v with
  | flag | number => exact ⟨.unchanged,rfl⟩
  | words xs =>
    cases xs with
    | nil => exact ⟨.unchanged,rfl⟩
    | cons x xs => exact ⟨.write _ (Vector.vacant a r s d),by simp [place,Slot.contents,Heap.put]⟩

theorem computed (a : Allocator) (r : Roots) (h : Heap) (s : File) (e : TExpr) (d : Nat) :
    Both (fun p v => Effect r s d h p.1 ∧ p.2.contents p.1 = some v)
      (compute a r h s e) (Raw.value (vals h s) e) := by
  have direct (o : TOp) : Both (fun p v => Effect r s d h p.1 ∧ p.2.contents p.1 = some v)
      ((fetch s o).map fun x => (h,x)) (o.typed (read (vals h s))) := by
    rcases (fetched h s o).split with ⟨l,r⟩ | ⟨x,v,l,r,ok⟩
    · rw [l,r]
      exact .none
    · rw [l,r]
      exact .some ⟨.unchanged,ok⟩
  have general : ∀ v : Option Value, Both (fun p v => Effect r s d h p.1 ∧ p.2.contents p.1 = some v)
      (v.map (place a r h s)) v := by
    intro v
    cases v with
    | none => exact .none
    | some v => exact .some (placed a r h s v d)
  cases e with
  | use o => simpa [compute,Raw.value,RuntimeRaw.value] using direct o
  | load p =>
    rcases p with ⟨i,_|j⟩
    · simpa [compute,Raw.value,RuntimeRaw.value,atPlace,TOp.typed] using direct (.copy i)
    · exact general _
  | _ => exact general _

/-- The target of an indexed write. In place exactly for a single holder,
    otherwise in a block that nobody holds. -/
theorem detached (hit : s[d]? = some x) (ok : Vector.modify a r h s v x = some (h',y)) :
    Effect r s d h h' ∧ y.contents h' = some v := by
  have made := Vector.modified hit ok
  refine ⟨made.effect,?_⟩
  cases made with
  | owned | clone => rfl
  | arc => simp [Slot.contents,Heap.put]

theorem always (a : Allocator) (r : Roots) (h : Heap) (s : File) (v : Value)
    (seen : ∃ w, x.contents h = some w) : ∃ z, Vector.modify a r h s v x = some z := by
  obtain ⟨_,seen⟩ := seen
  cases x <;> first | exact ⟨_,rfl⟩ | cases seen

/-- A statement inside its frame gives the values of the value machine and
    leaves the frames that wait as they are. -/
theorem carried (a : Allocator) (host : List Nat) (h : Heap) (files : List File) (s : File)
    (stmt : TStmt) :
    Both (fun p u => vals p.1 p.2 = u ∧ Keeps (around host files) h p.1)
      (exec a host h files s stmt) (plain (vals h s) stmt) := by
  cases stmt with
  | letv d e =>
    simp only [exec,plain]
    rcases (computed a (around host files) h s e d).split with ⟨l,r⟩ | ⟨p,v,l,r,effect,seen⟩
    · rw [l,r]
      exact .none
    rw [l,r]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rcases (writtenIn effect seen).split with ⟨l,r⟩ | ⟨t,u,l,r,same⟩
    · rw [l,r]
      exact .none
    · rw [l,r]
      exact .some ⟨same,effect.keeps⟩
  | assign pl o =>
    rcases pl with ⟨d,_|j⟩
    · simp only [exec,plain,writeAt]
      rcases (fetched h s o).split with ⟨l,r⟩ | ⟨x,v,l,r,seen⟩
      · rw [l,r]
        exact .none
      rw [l,r]
      simp only [Option.bind_eq_bind,Option.bind_some]
      rcases (kept seen s d).split with ⟨l,r⟩ | ⟨t,u,l,r,same⟩
      · rw [l,r]
        exact .none
      · rw [l,r]
        exact .some ⟨same,Keeps.same⟩
    · simp only [exec,plain,writeAt,← peeked]
      cases o.typed (read (vals h s)) with
      | none => exact .none
      | some v =>
        cases index : read (vals h s) j with
        | none => cases v <;> exact .none
        | some w =>
          cases w with
          | flag | words => cases v <;> exact .none
          | number tag i =>
            rw [readValues]
            cases hit : s[d]? with
            | none => cases v <;> exact .none
            | some x =>
              cases seen : x.contents h with
              | none => cases v <;> simp [seen] <;> exact .none
              | some w =>
                cases w with
                | flag | number => cases v <;> simp [seen] <;> exact .none
                | words xs =>
                  by_cases fit : i < xs.length
                  · cases v with
                    | flag | words => simp [seen,guard,fit]; exact .none
                    | number ty n =>
                      obtain ⟨⟨h',y⟩,made⟩ :=
                        always a (around host files) h s (.words (xs.set i n)) ⟨_,seen⟩
                      obtain ⟨effect,value⟩ := detached hit made
                      have size : d < s.size := (Array.getElem?_eq_some_iff.mp hit).choose
                      have width : (vals h s).size = s.size := by simp [Storage.Memory.values]
                      simp only [seen,guard,fit,made,put,width,size,if_true,Option.bind_eq_bind,
                        Option.bind_some,Option.pure_def]
                      exact .some ⟨by rw [written effect,value],effect.keeps⟩
                  · cases v <;> simp [seen,guard,fit] <;> exact .none
  | bounds d o pl =>
    simp only [exec,plain,storeBounds]
    cases Cursor.index (vals h s) o with
    | none => exact .none
    | some i =>
      cases Cursor.length (vals h s) pl with
      | none => exact .none
      | some n =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases boundsValue (i : Int) n with
        | none => exact .none
        | some v =>
          simp only [Option.bind_some]
          rcases (kept (x := .val v) (h := h) rfl s d).split with ⟨l,r⟩ | ⟨t,u,l,r,same⟩
          · rw [l,r]
            exact .none
          · rw [l,r]
            exact .some ⟨same,Keeps.same⟩
  | _ => exact .none

def Given (h : Heap) (p : File × List Slot × Cursor.Roots)
    (q : Slots × List Value × Cursor.Roots) : Prop :=
  vals h p.1 = q.1 ∧ p.2.1.map (Slot.contents h) = q.2.1.map some ∧ p.2.2 = q.2.2

theorem lent (h : Heap) (s : File) (k : Nat) (args : List TArg) :
    Both (Given h) (lend s k args)
      ((Cursor.bind (vals h s) k args).map fun b => (b.slots,b.params,b.roots)) := by
  induction args generalizing s k with
  | nil => exact .some ⟨rfl,rfl,rfl⟩
  | cons arg args ih =>
    have later : ∀ (got : Option Slot) (value : Option Value) (t : File),
        Both (fun x v => x.contents h = some v) got value →
        Both (Given h)
          (got.bind fun x => (lend t (k+1) args).bind fun q =>
            some (q.1,x::q.2.1,Cursor.record k arg q.2.2))
          ((value.bind fun v => (Cursor.bind (vals h t) (k+1) args).bind fun b =>
            some (⟨v::b.params,b.slots,Cursor.record k arg b.roots⟩ : Cursor.Binding)).map
              fun b => (b.slots,b.params,b.roots)) := by
      intro got value t one
      rcases one.split with ⟨rfl,rfl⟩ | ⟨x,v,rfl,rfl,seen⟩
      · exact .none
      have rest := ih t (k+1)
      cases left : Cursor.bind (vals h t) (k+1) args with
      | none =>
        rw [left] at rest
        rcases rest.split with ⟨l,_⟩ | ⟨_,_,_,r,_⟩
        · simp only [Option.bind_some,l]
          exact .none
        · cases r
      | some b =>
        rw [left] at rest
        rcases rest.split with ⟨_,r⟩ | ⟨q,w,l,r,ok⟩
        · cases r
        cases r
        obtain ⟨slots,params,roots⟩ := ok
        simp only [Option.bind_some,l]
        refine .some ⟨slots,by simp [seen,params],?_⟩
        simp only at roots ⊢
        rw [roots]
    cases arg with
    | value o => exact later _ _ s (fetched h s o)
    | shared i => exact later _ _ s (fetched h s (.copy i))
    | mutable i =>
      have next := later _ _ (s.setIfInBounds i .uninit) (fetched h s (.copy i))
      rw [updated] at next
      exact next

theorem filled {xs : List Slot} {vs : List Value} (seen : xs.map (Slot.contents h) = vs.map some)
    (n : Nat) : vals h (fresh n xs) = setup n vs := by
  have len : xs.length = vs.length := by simpa using congrArg List.length seen
  simp [Storage.Memory.values,fresh,setup,seen,len,Slot.contents]

theorem returned (h : Heap) (finals caller : File) (roots : Cursor.Roots) :
    Both (fun t u => vals h t = u) (giveBack finals caller roots)
      (Cursor.writeRoots (vals h finals) (vals h caller) roots) := by
  induction roots generalizing finals caller with
  | nil => exact .some rfl
  | cons pair tail ih =>
    rcases pair with ⟨k,d⟩
    simp only [giveBack,Cursor.writeRoots]
    rcases (fetched h finals (.copy k)).split with ⟨l,r⟩ | ⟨x,v,l,r,seen⟩
    · have r : read (vals h finals) k = none := r
      rw [l,r]
      exact .none
    have r : read (vals h finals) k = some v := r
    rw [l,r]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rcases (kept seen caller d).split with ⟨l,r⟩ | ⟨t,u,l,r,same⟩
    · rw [l,r]
      exact .none
    have same : vals h t = u := same
    subst same
    rw [l,r]
    have rest := ih (finals.setIfInBounds k .uninit) t
    rwa [updated] at rest

theorem settled (seen : x.contents h = some v) (finals caller : File) (roots : Cursor.Roots)
    (d : Nat) :
    Both (fun t u => vals h t = u) ((blocks a host).settle finals caller roots d x)
      (settle (vals h finals) (vals h caller) roots d v) := by
  simp only [blocks,settle]
  rcases (returned h finals caller roots).split with ⟨l,r⟩ | ⟨t,u,l,r,same⟩
  · rw [l,r]
    exact .none
  have same : vals h t = u := same
  subst same
  rw [l,r]
  exact kept seen t d

run_cmd do
  checkNativeProofAxioms ``computed
  checkNativeProofAxioms ``carried
  checkNativeProofAxioms ``lent
  checkNativeProofAxioms ``settled

end NativeProof.Frames.Flat
