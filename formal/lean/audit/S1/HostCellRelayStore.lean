import HostClosureTransfer
import EchoFixedStep

/-! Split a checked vector of captured arguments into its runtime
    scalar store and its table of shared handles. The question projection
    is separate. It uses Unit for a handle, while the runtime store must
    contain a hole at that address. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw.Full Raw.Full.ThreadQuestions SharedCells Closure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def scalar : Slot → Raw.Full.Value
  | .signed x => number x .I64
  | .unsigned y => number y .U64
  | .cell .. => Raw.Full.empty

def handle : Slot → Option Handle
  | .cell h _ => some h
  | _ => none

def table (xs : List Slot) (i : Nat) : Option Handle := xs[i]?.bind handle

def projected (xs : List Slot) : List Raw.Full.Value :=
  (xs.map Slot.value).map HostSpawn.Decoded.project

def ordinary (xs : List Slot) (width : Nat) : Store :=
  ⟨xs.map scalar ++ List.replicate (width-xs.length) Raw.Full.empty,[],[]⟩

def valid : Slot → Bool
  | .signed x => Raw.Data.inRange .I64 x
  | .unsigned y => Raw.Data.inRange .U64 y
  | .cell h t => 0 < h.id && match h.kind with
    | .mutex => decide (t = .Refined h.tag)
    | .atomic => decide (t = .Int .U64)

def checked (xs : List Slot) : Bool :=
  xs.all valid && decide (((xs.filterMap handle).map (·.id)).Nodup)

variable {p : Schema.Program} {f g : Func} {xs : List Slot} {x : Slot} {i n : Nat}

theorem splitType (ok : valid x = true) (p : Schema.Program) :
    fits p true 64 x.ty (scalar x) = true ∧
    fits p false 64 (carrier p x.ty) (HostSpawn.Decoded.project x.value) = true := by
  cases x with
  | signed x | unsigned x =>
    simp [valid,scalar,Slot.ty,Slot.value,HostSpawn.Decoded.project,HostSpawn.Decoded.word,
      carrier,number,fits,S1.Value.num] at ok ⊢
    exact ok
  | cell h t =>
    cases h with
    | mk id kind tag => cases kind <;> exact ⟨rfl,rfl⟩

theorem resident (ok : xs.all valid = true) (params : parameters f (xs.map Slot.ty) = true)
    (p : Schema.Program) :
    xs.length ≤ f.locals.length ∧ typed p f (ordinary xs f.locals.length) = true ∧
    Static.Admissible p (erase p f) (projected xs) := by
  obtain ⟨_,arity,locals⟩ := parameterTypes params
  have present (i : Nat) (x : Slot) (here : xs[i]? = some x) :
      ∃ d, f.locals[i]? = some d ∧ d.ty = x.ty :=
    locals i x.ty (by simp [here])
  have wide : xs.length ≤ f.locals.length := by
    apply Nat.le_of_not_gt; intro short
    obtain ⟨d,found,_⟩ := present _ _ (List.getElem?_eq_getElem short)
    simp at found
  refine ⟨wide,?_,?_⟩
  · simp only [typed,ordinary,List.length_append,List.length_map,List.length_replicate,
      Bool.and_eq_true,beq_iff_eq,Static.zipAll]
    refine ⟨by omega,?_⟩
    intro k v d read decl
    by_cases inside : k < (xs.map scalar).length
    · rw [List.getElem?_append_left inside,List.getElem?_map] at read
      obtain ⟨s,hit,rfl⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨a,whereAt,ty⟩ := present _ _ hit
      cases Option.some.inj (whereAt.symm.trans decl)
      rw [ty]
      exact (splitType (List.all_eq_true.mp ok s (List.mem_of_getElem? hit)) p).1
    · rw [List.getElem?_append_right (by omega),List.getElem?_replicate] at read
      split at read <;> cases read
      rfl
  · refine ⟨by simp [erase,arity,projected],?_,?_,?_⟩
    · intro k v d read decl
      simp only [erase,projected,List.getElem?_map,Option.map_eq_some_iff] at read decl
      obtain ⟨_,⟨s,hit,rfl⟩,rfl⟩ := read
      obtain ⟨d,found,rfl⟩ := decl
      obtain ⟨a,whereAt,ty⟩ := present _ _ hit
      cases Option.some.inj (whereAt.symm.trans found)
      simp only [ty]
      exact (splitType (List.all_eq_true.mp ok s (List.mem_of_getElem? hit)) p).2
    · intro v mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact (HostSpawn.Decoded.bare x).1
    · have nil : (projected xs).flatMap Raw.Full.Value.owners = [] := by
        refine List.flatMap_eq_nil_iff.mpr ?_
        intro v mem
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
        exact (HostSpawn.Decoded.bare x).2.1
      simp [nil]

theorem vacant (live : (table xs i).isSome = true) :
    (ordinary xs n).locals[i]? = some Raw.Full.empty := by
  unfold table at live
  cases hit : xs[i]? with
  | none => simp [hit] at live
  | some x =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    have : i < (xs.map scalar).length := by simpa
    simp only [ordinary,List.getElem?_append_left this,List.getElem?_map,hit,Option.map_some]
    cases x <;> simp [handle,scalar,hit] at live ⊢

theorem supported (ok : contract f g (xs.map Slot.ty) = true) :
    FixedSlots.Supports (FixedSlots.roots g) (table xs) := by
  have live := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  intro i
  rw [live]
  simp only [plan,List.mem_filterMap,List.mem_map,Prod.exists,List.mem_zipIdx_iff_getElem?,
    List.getElem?_map,Option.map_eq_some_iff]
  cases hit : xs[i]? with
  | none => simp [table,hit]
  | some x =>
    cases x with
    | signed x | unsigned x => simp [table,hit,handle,Slot.ty,FixedSlots.external]
    | cell h t =>
      cases h with
      | mk id kind tag =>
        cases kind <;> simp [table,hit,handle,Slot.ty,FixedSlots.external]

/-- The dynamic argument vector must match each delivered number or
    handle. The grant comparison also checks the erased cell tag. -/
def equalValue (x : Slot) (v : S1.Value) : Bool :=
  match x,v with
  | .signed a,.scalar (.num .i64 b) | .unsigned a,.scalar (.num .u64 b) => a == b
  | .cell h _,.shared (.mutex i) => h.id == i && match h.kind with
    | .mutex => true
    | _ => false
  | .cell h _,.shared (.atomic i) => h.id == i && match h.kind with
    | .atomic => true
    | _ => false
  | _,_ => false

def grants : List Handle → List Handle → Bool
  | [],[] => true
  | x::xs,y::ys => HostSpawn.same x y && grants xs ys
  | _,_ => false

def received (a : HostSpawn.Request) (n : Nat) (xs : List Slot) : Bool :=
  n == xs.length && grants a.copies (xs.filterMap handle) &&
    xs.zipIdx.all fun (x,i) => (a.entry i).any (equalValue x)

theorem exactValue {v : S1.Value} (ok : equalValue x v = true) : v = x.value := by
  unfold equalValue at ok
  split at ok <;> try contradiction
  · rw [beq_iff_eq] at ok
    subst_vars
    rfl
  · rw [beq_iff_eq] at ok
    subst_vars
    rfl
  all_goals
    obtain ⟨id,kind⟩ := Bool.and_eq_true_iff.mp ok
    rw [beq_iff_eq] at id
    subst_vars
    split at kind <;> try contradiction
    simp [Slot.value,wrapped,raw, *]

theorem exactGrants {hs ks : List Handle} (ok : grants hs ks = true) : hs = ks := by
  induction hs generalizing ks with
  | nil => cases ks <;> first | rfl | contradiction
  | cons h hs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
      rw [HostSpawn.sameIff.mp eq,ih rest]

theorem captured {a : HostSpawn.Request} {parent : HostSpawn.Snapshot}
    {dst fid : Nat} {args : List Schema.Operand}
    (ready : HostSpawn.Decoded.Prepared f parent dst fid args a)
    (ok : received a args.length xs = true) :
    a.entry = loaded xs ∧ a.copies = xs.filterMap handle ∧
      ∀ h ∈ xs.filterMap handle, h ∈ parent.grants.cells := by
  simp only [received,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨count,ids⟩,slots⟩ := ok
  have eq := exactGrants ids
  refine ⟨?_,eq,?_⟩
  · obtain ⟨_,vs,_,_,shape,take⟩ := ready.arguments
    have len := (HostSpawn.Decoded.counts take).1.trans count
    funext i
    simp only [loaded,List.getElem?_map]
    cases atX : xs[i]? with
    | none =>
      rw [shape,List.getElem?_eq_none (by simpa [len] using atX)]
      rfl
    | some x =>
      have keep := List.all_eq_true.mp slots (x,i) (List.mem_zipIdx_iff_getElem?.mpr atX)
      obtain ⟨v,hit,good⟩ := (Option.any_eq_true ..).mp keep
      exact hit.trans (congrArg some (exactValue good))
  · rw [← eq]
    intro h live
    have granted := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready.checked).2 h live
    obtain ⟨k,mem,same⟩ := List.any_eq_true.mp granted
    exact (HostSpawn.sameIff.mp same).symm ▸ mem

#print axioms exactValue
#print axioms exactGrants
#print axioms captured
#print axioms splitType
#print axioms resident
#print axioms vacant
#print axioms supported
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
