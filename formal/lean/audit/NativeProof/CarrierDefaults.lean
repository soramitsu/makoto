import audit.NativeProof.CarrierDefaultSource
import audit.NativeProof.GroundValues
import audit.NativeProof.ServiceVector

/-! Defaults of the raw Lean carriers in the dependency-ordered type
declarations of the obligation generator. Fields keep declaration order. Names identify the constructor
and projection positions used by the printer and the datatype table. -/
namespace NativeProof.CarrierDefaults

mutual
  inductive Shape where
    | unit | boolean | machineInt (kind : Nat) | bigInt | bigUint | mathInt | mathNat
    | refined (base : Shape)
    | array (element : Shape) (length : Nat) | slice (element : Shape) | seq (element : Shape)
    | vector (element : Shape) | option (element : Shape)
    | enumeration (owner : String) (variants : List String)
    | record (owner : String) (fields : Fields)
  inductive Fields where | nil | cons (name : String) (ty : Shape) (tail : Fields)
end

mutual
  def Value : Shape → Type
    | .unit => Unit | .boolean => Bool
    | .machineInt _ | .bigInt | .bigUint | .mathInt | .mathNat => Int
    | .refined t => Value t
    | .array t _ | .slice t | .seq t => List (Value t)
    | .vector t => Makoto.V2.Vec (Value t)
    | .option t => Option (Value t)
    | .enumeration _ vs => Fin vs.length
    | .record _ fs => FieldValues fs
  def FieldValues : Fields → Type
    | .nil => Unit | .cons _ t fs => Value t × FieldValues fs
end

mutual
  def valid : Shape → Prop
    | .enumeration _ vs => vs ≠ []
    | .record _ fs => validFields fs
    | .refined t | .array t _ | .slice t | .seq t | .vector t | .option t => valid t
    | _ => True
  def validFields : Fields → Prop
    | .nil => True | .cons _ t fs => valid t ∧ validFields fs
end

def variant (first : Bool) : (vs : List String) → Option (Fin vs.length)
  | [] => none
  | _::rest => if first then some ⟨0, Nat.zero_lt_succ _⟩
               else some ⟨rest.length, Nat.lt_succ_self _⟩

/- Interpretation of the instance/term emitted by `inhabited` in ob_defs.mkt
and `default_term` in ob_render.mkt. -/
mutual
  def literal : (t : Shape) → Option (Value t)
    | .unit => some ()
    | .boolean => some Source.termBool
    | .machineInt _ | .bigInt | .bigUint | .mathInt | .mathNat => some Source.termInt
    | .refined t => literal t
    | .array _ _ | .slice _ | .seq _ => some []
    | .vector _ => some ⟨[],Source.termCapacity⟩
    | .option _ => some none
    | .enumeration _ vs => variant true vs
    | .record _ fs => literals fs
  def literals : (fs : Fields) → Option (FieldValues fs)
    | .nil => some ()
    | .cons _ t fs => do return (← literal t, ← literals fs)
end

mutual
  theorem total (t : Shape) (good : valid t) : (literal t).isSome := by
    cases t with
    | refined t => exact total t good
    | record _ fs => exact totalFields fs good
    | enumeration _ vs =>
      cases vs with
      | nil => exact False.elim (good rfl)
      | cons v vs => rfl
    | _ => rfl
  termination_by structural t
  theorem totalFields (fs : Fields) (good : validFields fs) : (literals fs).isSome := by
    cases fs with
    | nil => rfl
    | cons k t rest =>
      obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (total t good.1)
      obtain ⟨tail,h'⟩ := Option.isSome_iff_exists.mp (totalFields rest good.2)
      simp [literals,h,h']
  termination_by structural fs
end

def instanceTerm : (t : Shape) → Option (Value t)
  | .enumeration _ vs => variant Source.instanceFirst vs
  | t => literal t

theorem instance_term (t : Shape) : instanceTerm t = literal t := by
  cases t <;> rfl

@[reducible] def instanceOf (t : Shape) (good : valid t) : Inhabited (Value t) :=
  ⟨(instanceTerm t).get (by rw [instance_term]; exact total t good)⟩

/-- Partial execution of `default_value` in ob_ground.mkt, including the shared field
budget and depth check. Refinement aliases already erased in the carrier map
consume no depth or room. Arrays, slices and sequences all have list carrier. -/
private def checked (depth room : Nat) (k : Nat → Option α) : Option α :=
  match room with
  | 0 => none
  | n+1 => if depth > Source.maxDepth then none else k n

mutual
  def ground : (t : Shape) → Nat → Nat → Option (Value t × Nat)
    | .refined t, d,r => ground t d r
    | .unit,d,r => checked d r (fun n => some ((),n))
    | .boolean,d,r => checked d r (fun n => some (Source.groundBool,n))
    | .machineInt _,d,r | .bigInt,d,r | .bigUint,d,r | .mathInt,d,r | .mathNat,d,r =>
      checked d r (fun n => some (Source.groundInt,n))
    | .array _ _,d,r | .slice _,d,r | .seq _,d,r => checked d r (fun n => some ([],n))
    -- `default_value` allocates one record directly with an empty list and a
    -- separate capacity. Neither field recursively consumes the budget.
    | .vector _,d,r => checked d r (fun n => some (⟨[],Source.groundCapacity⟩,n))
    | .option _,d,r => checked d r (fun n => some (none,n))
    | .enumeration _ vs,d,r => checked d r (fun n => (variant Source.groundFirst vs).map (·,n))
    | .record _ fs,d,r => checked d r (groundFields fs (d+1))
  def groundFields : (fs : Fields) → Nat → Nat → Option (FieldValues fs × Nat)
    | .nil,_,r => some ((),r)
    | .cons _ t fs,d,r => do
      let (v,next) ← ground t d r
      let (tail,left) ← groundFields fs d next
      return ((v,tail),left)
end

private theorem checked_some {k : Nat → Option α} (h : checked d r k = some v) :
    ∃ n, k n = some v := by
  cases r with
  | zero => simp [checked] at h
  | succ n =>
    exact ⟨n,by by_cases bounds : d > Source.maxDepth <;> simp_all [checked]⟩

mutual
  theorem ground_literal (t : Shape) (d r n : Nat) (v : Value t)
      (h : ground t d r = some (v,n)) : literal t = some v := by
    cases t with
    | refined t => exact ground_literal t d r n v h
    | record owner fs =>
      obtain ⟨k,hk⟩ := checked_some h
      exact ground_fields fs _ k n v hk
    | enumeration owner vs =>
      obtain ⟨k,hk⟩ := checked_some h
      obtain ⟨e,he,q⟩ := Option.map_eq_some_iff.mp hk
      have eq : e=v := congrArg Prod.fst q
      simpa [literal,Source.instanceFirst,Source.groundFirst,eq] using he
    | _ =>
      obtain ⟨k,hk⟩ := checked_some h
      exact congrArg (fun p => some p.1) (Option.some.inj hk)
  termination_by structural t
  theorem ground_fields (fs : Fields) (d r n : Nat) (vs : FieldValues fs)
      (h : groundFields fs d r = some (vs,n)) : literals fs = some vs := by
    cases fs with
    | nil => exact congrArg (fun p => some p.1) (Option.some.inj h)
    | cons k t fs =>
      obtain ⟨v,next,hv,tail,ht,eq⟩ :
          ∃ v next, ground t d r = some (v,next) ∧
            ∃ tail, groundFields fs d next = some (tail,n) ∧ (v,tail)=vs := by
        simpa [groundFields,Bind.bind,Option.bind_eq_some_iff] using h
      subst vs
      simp [literals,ground_literal t d r next v hv,ground_fields fs d next n tail ht]
  termination_by structural fs
end

theorem ground_default (t : Shape) (good : valid t) (v : Value t)
    (ok : ground t d r = some (v,left)) : (instanceOf t good).default = v := by
  apply Option.some.inj
  exact (Option.some_get _).trans ((instance_term t).trans (ground_literal t d r left v ok))

/-- The independently specified rules-2 carrier agrees with both default
projections, including capacity, even when its element is not inhabited. -/
theorem vector_default (t : Shape) :
    literal (.vector t) = some (default : Makoto.V2.Vec (Value t)) ∧
    ground (.vector t) 0 1 = some ((default : Makoto.V2.Vec (Value t)),0) :=
  ⟨rfl,rfl⟩

/-- Witnesses for the fresh option tag and element of `parts` in np_records.mkt under either
constructor, including the fresh element that exists on the absent branch. -/
theorem option_parts (t : Shape) (good : valid t) (o : Option (Value t)) :
    ∃ (tag : Prop) (payload : Value t), (o = none ↔ ¬tag) ∧
      (∀ x, o = some x ↔ tag ∧ x=payload) := by
  cases o with
  | none => exact ⟨False,(instanceOf t good).default,by simp⟩
  | some x => exact ⟨True,x,by simp [eq_comm]⟩

def allocatedPayload (t : Shape) := if Source.payloadCarrier then t else .mathInt

theorem records_parts (t : Shape) (good : valid t) (o : Option (Value t)) :
    allocatedPayload t = t ∧ ∃ (tag : Prop) (payload : Value t), (o = none ↔ ¬tag) ∧
      (∀ x, o = some x ↔ tag ∧ x=payload) := ⟨rfl, option_parts t good o⟩

theorem enum_tag {vs : List String} (tag : Value (.enumeration n vs)) :
    0 ≤ (tag.val : Int) ∧ (tag.val : Int) < (vs.length : Int) := by
  have := tag.isLt
  omega

inductive Field : Shape → Fields → Type where
  | here : Field t (.cons name t fs)
  | there : Field t fs → Field t (.cons name u fs)

def field (p : Field t fs) (values : FieldValues fs) : Value t :=
  match p with | .here => values.1 | .there rest => field rest values.2

theorem field_default (p : Field t fs) (v : FieldValues fs) (h : literals fs = some v) :
    literal t = some (field p v) := by
  induction p with
  | here | there =>
    simp only [literals,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨x,hx,tail,ht,rfl⟩ := h
    first | exact hx | exact (by solve_by_elim)

/-- The actual list-get semantics uses the qualified carrier's own instance. -/
theorem source_read (t : Shape) (good : valid t) (v : Value t) (ok : ground t d r = some (v,left))
    (xs : List (Value t)) (i : Int) (cap : Nat) (fits : xs.length ≤ cap) :
    ((GroundValues.hostIndex cap i).bind (fun j => xs[j]?)).getD v =
      @Makoto.Seq.get (Value t) (instanceOf t good) xs i := by
  letI := instanceOf t good
  rw [←ground_default t good v ok]
  exact GroundValues.read_correct xs i cap fits

theorem source_repeated (t : Shape) (good : valid t) (v : Value t)
    (ok : ground t d r = some (v,left)) (n : Nat) (x : Value t) (i : Int) :
    (if 0 ≤ i ∧ i < (n : Int) then x else v) =
      @Makoto.Seq.get (Value t) (instanceOf t good) (List.replicate n x) i := by
  letI := instanceOf t good
  rw [←ground_default t good v ok]
  exact GroundValues.repeated_read n x i

end NativeProof.CarrierDefaults
