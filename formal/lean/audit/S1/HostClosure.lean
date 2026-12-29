import SharedValues
import EchoFixedSlots

/-! Transfer an ordered vector of scalar and shared captures to a direct
    unit callee. The address-free frame erases cell tags. The registry,
    payload invariants and execution of the callee are separate duties. -/
namespace Makoto.S1.HostLive.Closure
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

inductive Slot where
  | signed (z : Int)
  | unsigned (z : Int)
  | cell (h : Handle) (mutexPayload : Schema.Ty)

def Slot.ty : Slot → Schema.Ty
  | .signed _ => .Int .I64
  | .unsigned _ => .Int .U64
  | .cell h t => match h.kind with
    | .mutex => .Shared (.Mutex t)
    | .atomic => .Shared (.Atomic (.Int .U64))

def Slot.value : Slot → Value
  | .signed z => .num .i64 z
  | .unsigned z => .num .u64 z
  | .cell h _ => wrapped h

def Slot.keep : Slot → Option Value
  | .cell .. => none
  | x => some x.value

def loaded (xs : List Slot) : Frame := fun i => (xs.map Slot.value)[i]?
def remaining (xs : List Slot) : Frame := fun i => xs[i]?.bind Slot.keep

/-- The bit selects a move. No indirect argument or literal is decoded. -/
def decode : Arg → Option (Bool × Nat)
  | .Value (.Copy i) => some (false,i)
  | .Value (.Move i) => some (true,i)
  | _ => none

def plan (ts : List Schema.Ty) (k : Nat := 0) :=
  (ts.zipIdx k).map fun (t,i) => (FixedSlots.external t,i)

def read : Bool × Nat → Makoto.S1.Operand
  | (false,i) => .copy i
  | (true,i) => .move i

def relay (s : Frame) (args : List Arg) : Option (Frame × Frame) := do
  let ops ← args.mapM decode
  let (vs,u) ← operands s (ops.map read)
  return (fun i => vs[i]?,u)

/-- The alternative local cleanup path releases each handle by Drop.
    This is compared with the caller's residue after a successful move. -/
def dispose : Frame → List (Bool × Nat) → Option Frame
  | s,[] => some s
  | s,(false,_) :: rest => dispose s rest
  | s,(true,i) :: rest => do dispose (← dropPlace s ⟨i,[]⟩) rest

def clear (s : Frame) (k : Nat) (x : Slot) : Frame :=
  if FixedSlots.external x.ty then setSlot s k none else s

theorem head {s : Frame} {k : Nat} {x : Slot} (has : s k = some x.value) :
    operand s (read (FixedSlots.external x.ty,k)) = some (x.value,clear s k x) ∧
    clear s k x k = x.keep ∧
    (FixedSlots.external x.ty = true →
      operand s (.copy k) = none ∧ dropPlace s ⟨k,[]⟩ = some (clear s k x)) := by
  cases x with
  | signed z | unsigned z =>
    refine ⟨?_,has,fun h => by contradiction⟩
    rw [show read (FixedSlots.external _ ,k) = .copy k from rfl,operand,readSlot,has]
    rfl
  | cell h t =>
    cases h with
    | mk id kind tag =>
      cases kind <;>
        exact ⟨moved has,if_pos rfl,fun _ => ⟨copyRefused has,dropped has⟩⟩

private theorem deliver (xs : List Slot) (s : Frame) (k : Nat)
    (loadedAt : ∀ i, s (k+i) = loaded xs i) :
    ∃ u, operands s ((plan (xs.map Slot.ty) k).map read) = some (xs.map Slot.value,u) ∧
      dispose s (plan (xs.map Slot.ty) k) = some u ∧
      (∀ i, i < k → u i = s i) ∧ (∀ i, u (k+i) = remaining xs i) := by
  induction xs generalizing k s with
  | nil => exact ⟨s,rfl,rfl,fun _ _ => rfl,fun i => (loadedAt i).trans (by simp [loaded,remaining])⟩
  | cons x xs ih =>
    have has : s k = some x.value := loadedAt 0
    obtain ⟨first,keep,disposal⟩ := head has
    have elsewhere (i : Nat) (ne : i ≠ k) : clear s k x i = s i := by
      unfold clear
      split
      · exact slot_frame _ _ ne
      · rfl
    have rest (i : Nat) : clear s k x (k+1+i) = loaded xs i := by
      rw [elsewhere _ (by omega),show k+1+i = k+(i+1) by omega,loadedAt]
      simp [loaded]
    obtain ⟨u,moves,drops,before,after⟩ := ih _ _ rest
    refine ⟨u,?_,?_,fun i lt => (before i (by omega)).trans (elsewhere i (by omega)),?_⟩
    · simp only [List.map_cons,plan,List.zipIdx_cons] at moves ⊢
      simp [operands,first,moves,-List.map_map]
    · simp only [List.map_cons,plan,List.zipIdx_cons] at drops ⊢
      cases e : FixedSlots.external x.ty with
      | false =>
        rw [show clear s k x = s by simp [clear,e]] at drops
        exact drops
      | true => simp [dispose,(disposal e).2,drops]
    · intro i
      cases i with
      | zero => exact (before k (by omega)).trans keep
      | succ i =>
        rw [show k + i.succ = k + 1 + i by omega,after]
        simp [remaining]

theorem passed {args : List Arg} (xs : List Slot)
    (ok : args.mapM decode = some (plan (xs.map Slot.ty))) :
    relay (loaded xs) args = some (loaded xs,remaining xs) ∧
    dispose (loaded xs) (plan (xs.map Slot.ty)) = some (remaining xs) := by
  obtain ⟨u,moves,drops,_,rest⟩ := deliver xs (loaded xs) 0 (fun i => by rw [Nat.zero_add])
  have eq : u = remaining xs := funext fun i => by simpa using rest i
  subst u
  refine ⟨?_,drops⟩
  simp only [relay,ok,Option.bind_eq_bind,Option.bind_some,moves]
  rfl

theorem linear {xs : List Slot} {i : Nat} {h : Handle} {t : Schema.Ty}
    (cell : xs[i]? = some (.cell h t)) :
    operand (loaded xs) (.copy i) = none ∧ remaining xs i = none ∧
    operand (remaining xs) (.move i) = none ∧ dropPlace (remaining xs) ⟨i,[]⟩ = none := by
  have has : loaded xs i = some (wrapped h) := by simp [loaded,cell,Slot.value]
  have gone : remaining xs i = none := by simp [remaining,cell,Slot.keep]
  refine ⟨copyRefused has,gone,?_,?_⟩
  · rw [operand,readSlot,gone]
    rfl
  · unfold dropPlace readView view
    rw [gone]
    rfl

def supported : Schema.Ty → Bool
  | .Int .U64 | .Int .I64 => true
  | t => FixedSlots.external t

def parameters (f : Func) (ts : List Schema.Ty) :=
  f.intrinsic.isNone && f.body.isSome && f.effects.contains .Thread &&
  decide (f.ret = .Unit) && f.requires.isEmpty &&
  decide (f.params.length = ts.length) && ts.zipIdx.all fun (t,i) =>
    supported t && ((f.params[i]?).any fun a => a.localId == i && a.mode == .Value) &&
    ((f.locals[i]?).any fun d => !d.ghost && !d.isMutable && decide (d.ty = t))

def contract (f g : Func) (ts : List Schema.Ty) :=
  parameters f ts && parameters g ts && decide (f.locals.length = ts.length) &&
    g.effects.all f.effects.contains && decide (FixedSlots.roots f = FixedSlots.roots g) &&
    decide (FixedSlots.roots g = (plan ts).filterMap fun (move,i) => if move then some i else none)

def accepts (p : Schema.Program) (src dst : Nat) (ts : List Schema.Ty) : Bool :=
  match p.fns[src]?,p.fns[dst]? with
  | some f,some g =>
    (src != dst) && contract f g ts && match f.body with
    | some [⟨.Call none (.Fn j) args [],0,_⟩,⟨.Return none,1,_⟩] =>
      j == dst && decide (args.mapM decode = some (plan ts))
    | _ => false
  | _,_ => false

variable {p : Schema.Program} {src dst : Nat}

theorem verified (xs : List Slot) (ok : accepts p src dst (xs.map Slot.ty) = true) :
    ∃ f g args a b, p.fns[src]? = some f ∧ p.fns[dst]? = some g ∧
      src ≠ dst ∧ contract f g (xs.map Slot.ty) = true ∧
      f.body = some [⟨.Call none (.Fn dst) args [],0,a⟩,⟨.Return none,1,b⟩] ∧
      args.mapM decode = some (plan (xs.map Slot.ty)) ∧
      relay (loaded xs) args = some (loaded xs, remaining xs) ∧
      dispose (loaded xs) (plan (xs.map Slot.ty)) = some (remaining xs) := by
  unfold accepts at ok
  split at ok <;> try contradiction
  rename_i f g caller callee
  obtain ⟨pair,body⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ne,decl⟩ := Bool.and_eq_true_iff.mp pair
  split at body <;> try contradiction
  rename_i j args a b code
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at body
  obtain ⟨rfl,readout⟩ := body
  exact ⟨f,g,args,a,b,caller,callee,by simpa using ne,decl,code,readout,passed xs readout⟩

#print axioms head
#print axioms passed
#print axioms linear
#print axioms verified
end Makoto.S1.HostLive.Closure
