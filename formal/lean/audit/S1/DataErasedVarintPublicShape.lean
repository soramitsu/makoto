import DataErasedVarintPublicInput

/-! Recover the machine cursor, payload and slice values from the
    checked types of the return and surviving exclusive parameters. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

variable {p : Program} {f : Func} {i j n : Nat} {args : List Value} {b : Budget}
    {out : Calls.Good} {v : Value} {ty : Ty}

theorem survives (index : p.fns[i]? = some f) (loan : j ∈ Calls.mutsOf f)
    (decl : (f.locals[j]?).map LocalDecl.ty = some ty)
    (run : Calls.Ensures p i args b n out) :
    Static.Has p false ty (slot out.memory.live.store j) := by
  obtain ⟨g,_,_,r,begins,_,state,_,_,_,_,_,intact,_⟩ := run
  have same := begins.2.1
  rw [index] at same
  cases same
  obtain ⟨u,at',ok⟩ := (Option.any_eq_true ..).mp (intact j loan)
  obtain ⟨d,here,typed⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true .. |>.mp ok).2
  rw [here] at decl
  rw [state,slot]
  change Static.Has p false ty ((r.locals[j]?).getD empty)
  rw [at',← Option.some.inj decl]
  exact Static.fitsHas typed

theorem valueType (index : p.fns[i]? = some f) (ret : f.ret = ty)
    (run : Calls.Ensures p i args b n out) : Static.Has p false ty out.value := by
  obtain ⟨g,_,_,_,begins,_,_,_,_,_,fit,_⟩ := run
  have same := begins.2.1
  rw [index] at same
  cases same
  rw [ret] at fit
  exact Static.fitsHas fit

theorem restored {k : Int} (typed : Static.Has p false (.Int .Usize) v)
    (eq : image v = .int k) : v = Full.number k .Usize := by
  cases typed <;> try contradiction
  simp [image,label,Image.int] at eq
  rw [eq]; rfl

theorem byteList (xs : List Value) (typed : ∀ u ∈ xs, Static.Has p false (.Int .U8) u) :
    ∃ data : List UInt8, data.map octet = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons v xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp typed
    obtain ⟨data,eq⟩ := ih tail
    cases head <;> try contradiction
    rename_i x ok
    simp [Data.inRange,Data.bits,Data.signed] at ok
    refine ⟨UInt8.ofNat x.toNat :: data,?_⟩
    simp [octet,Full.number,eq,Nat.mod_eq_of_lt (show x.toNat < 256 by omega)]
    omega

theorem bytesOf (typed : Static.Has p false (.Slice (.Int .U8)) v) :
    ∃ data : List UInt8, v = buffer data := by
  cases typed <;> try contradiction
  rename_i xs _ all
  obtain ⟨ys,h⟩ := byteList xs all
  exact ⟨ys,by simp [buffer,h]⟩

theorem result (ok : resultType p = true) (typed : Static.Has p false (.Enum 3) v) :
    (∃ u : Int, Data.inRange .U64 u = true ∧ v = .node (.variant 3 0) [Full.number u .U64]) ∨
    ∃ reason, v = .node (.variant 3 1) [reason] := by
  cases typed <;> try contradiction
  rename_i k d xs low len all found
  simp [resultType,found] at ok
  rw [ok.1] at low
  rw [ok.2] at len all
  match k with
  | 0 =>
    match xs with
    | [] | _::_::_ => simp at len
    | [u] =>
      have tag := all 0 u (.Int .U64) rfl rfl
      cases tag <;> try contradiction
      rename_i a valid
      exact .inl ⟨a,valid,rfl⟩
  | 1 =>
    match xs with
    | [] | _::_::_ => simp at len
    | [v] => exact .inr ⟨v,rfl⟩
  | _+2 => simp at low; omega

#print axioms survives
#print axioms bytesOf
#print axioms result
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
