import audit.NativeProof.RuntimeRvalue

/-! Executable interpretation of the typed source rvalues. Each successful
result carries its own derivation. No erased expression is evaluated here. -/
namespace NativeProof.RuntimeEval
open CoreExec TypeErasure RuntimeFrame RuntimeRvalue

/-- A successful operation retains its computed equality for composition. -/
def returned (r : Option α) : Option {v : α // r = some v} :=
  match r with
  | some v => some ⟨v,rfl⟩
  | none => none

private instance fitsDecision (v : Value) (t : Ty) : Decidable (Fits v t) := by
  cases v <;> cases t <;> unfold Fits <;> infer_instance

def hasType (v : Value) (t : Ty) : Bool := decide (Fits v t)

def tag : Value → Ty
  | .words _ => .slice | .number t _ => t | .flag _ => .flag

abbrev Answer (op : Bin) (a b : Value) := {v : Value // Binary op a b v}

def equal (neg : Bool) (a b : Value) : Option (Answer (if neg then .ne else .eq) a b) :=
  if ha : Fits a (tag a) then
    if hb : Fits b (tag a) then some ⟨_, .eqv neg (tag a) a b ha hb⟩ else none
  else none

def certify {α β : Type} {P : β → Prop} (value : α → β) : (raw : Option α) →
    (∀ x, raw = some x → P (value x)) → Option {v : β // P v}
  | none, _ => none
  | some x, proof => some ⟨value x, proof x rfl⟩

@[simp] theorem certified_value {α β : Type} {P : β → Prop} (value : α → β) (raw : Option α)
    (proof : ∀ x, raw = some x → P (value x)) :
    (certify value raw proof).unattach = raw.map value := by cases raw <;> rfl

def arith (op : RuntimeWord.Op) (t : Ty) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    Option (Answer (RuntimeWord.gate op) (.number t a) (.number t b)) :=
  certify (fun z : Int => .number t z.toNat) (RuntimeWord.execute op a b)
    (fun z ok => .arithmetic op t a b z ha hb ok)

def bin : (op : Bin) → (a b : Value) → Option (Answer op a b)
  | .eq, a, b => equal false a b
  | .ne, a, b => equal true a b
  | .shr, .number t a, .number .shift b => do
      if ha : a < 2^64 then
        certify (fun z : Int => .number t z.toNat) (RuntimeBits.shift a b)
          (fun z h => shift_from_source t a b z ha h)
      else none
  | op, .number t a, .number u b =>
      if h : t = u then h ▸ (show Option (Answer op (.number t a) (.number t b)) from
        if ha : a < 2^64 then
          if hb : b < 2^64 then
            match op with
            | .lt => some ⟨_, .ordered .lt .lt (by simp) t a b⟩
            | .le => some ⟨_, .ordered .le .le (by simp) t a b⟩
            | .gt => some ⟨_, .ordered .gt .gt (by simp) t a b⟩
            | .add => arith .add t a b ha hb
            | .sub => arith .sub t a b ha hb
            | .mul => arith .mul t a b ha hb
            | .mask => some ⟨_, mask_from_source t a b ha hb⟩
            | .div =>
                certify (fun z : Int => .number t z.toNat) (RuntimeBits.divide a b)
                  (fun z h => divide_from_source t a b z ha h)
            | _ => none
          else none
        else none)
      else none
  | _, _, _ => none

def eval (s : Slots) : (e : TExpr) → Option {v : Value // Eval s e v}
  | .use o => do
    let ⟨v,h⟩ ← returned (o.typed (read s))
    return ⟨v,.use h⟩
  | .binary op x y => do
    let ⟨a,ha⟩ ← returned (x.typed (read s))
    let ⟨b,hb⟩ ← returned (y.typed (read s))
    let ⟨z,hz⟩ ← bin op a b
    return ⟨z,.binary ha hb hz⟩
  | .neg o =>
    match h : o.typed (read s) with
    | some (.flag _) => some ⟨_,.boolNot h⟩
    | _ => none
  | .load p => do
    let ⟨v,h⟩ ← returned (atPlace s p)
    return ⟨v,.load h⟩
  | .len p =>
    match h : atPlace s p with
    | some (.words ns) => if w : ns.length < 2^64 then some ⟨_, .len h w⟩ else none
    | _ => none
  | .array xs => do
    let ⟨_,h⟩ ← returned (xs.mapM (readWord s))
    return ⟨_, .array h⟩
  | .repeat x n => do
    let ⟨_,h⟩ ← returned (readWord s x)
    return ⟨_, .repeated (count := n) h⟩

theorem rhs_sound (s : Slots) (e : TExpr) (result : {v : Value // Eval s e v})
    (_computed : eval s e = some result) : expr (erase s) e.erase = some result.val.erase :=
  eval_erases result.property

end NativeProof.RuntimeEval
