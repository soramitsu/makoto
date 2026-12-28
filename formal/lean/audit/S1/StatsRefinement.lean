import DataStaticType

/-! A one-level record refinement with two unsigned counters and an order
    invariant. The field numbers and the types of the predicate's operands
    are read from Core. Source names and spans do not determine validity. -/
namespace Makoto.S1.Raw.Full.StatsRefinement
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Layout where
  base : Nat
  word : IntTy
  deriving DecidableEq

def projection (l : Layout) (j : Nat) : Spec → Bool
  | ⟨.Lift ⟨.Field ⟨.SelfValue,.Struct i,_⟩ k,.Int t,_⟩,.MathInt,_⟩ =>
      decide (i = l.base ∧ k = j ∧ t = l.word)
  | _ => false

def orderedFields (l : Layout) : Spec → Bool
  | ⟨.Binary .Le a b,.Bool,_⟩ => projection l 1 a && projection l 0 b
  | _ => false

/-- Recover the record id and common width only from an actual type
    definition. A different field count or a different predicate fails. -/
def recognize (p : Program) (i : Nat) : Option Layout := do
  let some (.Refine r) := p.types[i]? | none
  let .Struct b := r.base | none
  let some (.Struct d) := p.types[b]? | none
  let [⟨_,.Int t⟩,⟨_,.Int u⟩] := d.fields | none
  guard (t = u ∧ (t = .U32 ∨ t = .U64))
  let l : Layout := ⟨b,t⟩
  guard (orderedFields l r.pred)
  return l

def Declared (p : Program) (i : Nat) (l : Layout) : Prop :=
  (l.word = .U32 ∨ l.word = .U64) ∧
  (∃ d a b, p.types[l.base]? = some (.Struct d) ∧
     d.fields = [⟨a,.Int l.word⟩,⟨b,.Int l.word⟩]) ∧
  (∃ r, p.types[i]? = some (.Refine r) ∧ r.base = .Struct l.base ∧
     orderedFields l r.pred = true)

variable {p : Program} {i : Nat} {l : Layout} {r s x : Int} {v : Value}

theorem declared (ok : recognize p i = some l) : Declared p i l := by
  unfold recognize at ok
  split at ok <;> try contradiction
  rename_i ref rr
  split at ok <;> try contradiction
  rename_i id rb
  split at ok <;> try contradiction
  rename_i d dd
  split at ok <;> try contradiction
  rename_i a t b u fs
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,w,_,q,e⟩ := ok
  simp [guard] at w q
  obtain ⟨rfl,width⟩ := w
  cases e
  refine ⟨?_,⟨d,a,b,dd,fs⟩,⟨ref,rr,rb,q⟩⟩
  by_cases h : t = .U32
  · exact .inl h
  · exact .inr (width h)

theorem recognize_iff : recognize p i = some l ↔ Declared p i l := by
  refine ⟨declared,?_⟩
  rintro ⟨width,⟨d,a,b,dd,fs⟩,⟨ref,rr,rb,pred⟩⟩
  simp [recognize,rr,rb,dd,fs,width,pred,guard]

/-- Interpret the two annotated field reads using the same numbered path
    as the store. Unsupported terms, missing fields and tag mismatches fail. -/
def lifted (v : Value) : Spec → Option Int
  | ⟨.Lift ⟨.Field ⟨.SelfValue,.Struct b,_⟩ k,.Int t,_⟩,.MathInt,_⟩ => do
    guard (v.kind = .record b)
    let .node (.number n u) [] ← get [k] v | none
    guard (u = t)
    return n
  | _ => none

def evaluate (v : Value) : Spec → Option Bool
  | ⟨.Binary .Le a b,.Bool,_⟩ => do
    let x ← lifted v a
    let y ← lifted v b
    return decide (x ≤ y)
  | _ => none

def value (l : Layout) (r s : Int) : Value :=
  .node (.record l.base) [number r l.word,number s l.word]

private theorem readProjection {j : Nat} {a : Spec}
    (ok : projection l j a = true) (atField : get [j] v = some (number x l.word))
    (tag : v.kind = .record l.base) : lifted v a = some x := by
  unfold projection at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  obtain ⟨rfl,rfl,rfl⟩ := ok
  simp [lifted,tag,atField,number,guard]

theorem evaluated {e : Spec} (ok : orderedFields l e = true) :
    evaluate (value l r s) e = some (decide (s ≤ r)) := by
  unfold orderedFields at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨a,b⟩ := ok
  have first := readProjection (v := value l r s) (x := s) a rfl rfl
  have last := readProjection (v := value l r s) (x := r) b rfl rfl
  simp [evaluate,first,last]

/-- The carrier is bounded and refinement erasure recovers the declared
    record. Neither fact implies the invariant. -/
theorem carrier (ok : recognize p i = some l) :
    Static.bounded p 64 (.Refined i) = true ∧
    Static.strip p 64 (.Refined i) = .Struct l.base := by
  obtain ⟨_,⟨_,_,_,dd,fs⟩,⟨_,rr,rb,_⟩⟩ := declared ok
  simp [Static.bounded,Static.strip,rr,rb,dd,fs]

/-- Complete executable inhabitants have exactly the two declared
    machine numbers in their original order. -/
theorem typed_iff (ok : recognize p i = some l) :
    Static.Has p false (.Refined i) v ↔
    ∃ r s, v = value l r s ∧ Data.inRange l.word r = true ∧ Data.inRange l.word s = true := by
  rw [← Static.stripHas (n := 64), (carrier ok).2]
  obtain ⟨_,⟨d,a,b,dd,fs⟩,_⟩ := declared ok
  constructor
  · intro h
    cases h with
    | gap bad => contradiction
    | @record _ d' xs found len fields =>
      rw [dd] at found
      cases found
      rw [fs] at len fields
      match xs with
      | [x,y] =>
        have left := fields 0 x ⟨a,.Int l.word⟩ rfl rfl
        have right := fields 1 y ⟨b,.Int l.word⟩ rfl rfl
        cases left with
        | gap bad => contradiction
        | number rn =>
          cases right with
          | gap bad => contradiction
          | number sn => exact ⟨_,_,rfl,rn,sn⟩
      | [] | [_] | _::_::_::_ => simp at len
  · rintro ⟨r,s,rfl,rn,sn⟩
    refine .record dd (by simp [fs]) ?_
    intro k x f someX someF
    rw [fs] at someF
    match k with
    | 0 => cases someX; cases someF; exact .number rn
    | 1 => cases someX; cases someF; exact .number sn
    | j+2 => simp at someX

/-- Validity uses the predicate in the refinement declaration, in addition
    to the erased typing relation of the executor. -/
def Valid (p : Program) (i : Nat) (v : Value) : Prop :=
  Static.Has p false (.Refined i) v ∧
  ∃ d, p.types[i]? = some (.Refine d) ∧ evaluate v d.pred = some true

theorem valid_iff (ok : recognize p i = some l) :
    Valid p i v ↔
      ∃ r s, v = value l r s ∧ Data.inRange l.word r = true ∧
        Data.inRange l.word s = true ∧ s ≤ r := by
  obtain ⟨_,_,⟨d,dd,_,pred⟩⟩ := declared ok
  rw [Valid,typed_iff ok]
  constructor
  · rintro ⟨⟨r,s,rfl,rn,sn⟩,e,ee,held⟩
    rw [dd] at ee
    cases ee
    exact ⟨r,s,rfl,rn,sn,by simpa [evaluated pred] using held⟩
  · rintro ⟨r,s,rfl,rn,sn,le⟩
    exact ⟨⟨r,s,rfl,rn,sn⟩,d,dd,by simp [evaluated pred,le]⟩

theorem pair_iff (ok : recognize p i = some l) :
    Valid p i (value l r s) ↔
      Data.inRange l.word r = true ∧ Data.inRange l.word s = true ∧ s ≤ r := by
  simp [valid_iff ok,value,number,and_assoc]

/-- A closed decision on a decoded program and a stored value. -/
def accepts (p : Program) (i : Nat) (v : Value) : Bool :=
  match recognize p i, p.types[i]? with
  | some _, some (.Refine d) => fits p false 64 (.Refined i) v && evaluate v d.pred == some true
  | _,_ => false

theorem reflects (ok : recognize p i = some l) : accepts p i v = true ↔ Valid p i v := by
  obtain ⟨_,_,⟨d,dd,_,_⟩⟩ := declared ok
  simp only [accepts,ok,dd,Bool.and_eq_true,beq_iff_eq,Valid,Option.some.injEq,TypeDef.Refine.injEq]
  constructor
  · exact fun ⟨h,q⟩ => ⟨Static.fitsHas h,d,rfl,q⟩
  · rintro ⟨h,e,rfl,q⟩
    exact ⟨Static.hasFits (carrier ok).1 h,q⟩

theorem accepted_iff : accepts p i v = true ↔ ∃ l, recognize p i = some l ∧ Valid p i v := by
  cases ok : recognize p i with
  | none => simp [accepts,ok]
  | some l => simp [reflects ok]

/-- The coercion is operationally erased. Its additional proof duty on
    a base-typed pair is exactly the order comparison. -/
theorem introduce (ok : recognize p i = some l) {σ τ : Store} {o : Operand}
    (read : readOperand σ o = some (value l r s,τ))
    (typed : Static.Has p false (.Struct l.base) (value l r s)) :
    compute σ (.Coerce o) = .ok (value l r s,τ) ∧
    (Valid p i (value l r s) ↔ s ≤ r) := by
  have h : Static.Has p false (.Refined i) (value l r s) := by
    rw [← Static.stripHas (n := 64),(carrier ok).2]
    exact typed
  rw [typed_iff ok] at h
  simp [value,number,and_assoc] at h
  exact ⟨by simp [compute,read,must],by simp [pair_iff ok,h]⟩

theorem zero (ok : recognize p i = some l) : Valid p i (value l 0 0) := by
  rw [pair_iff ok]
  rcases (declared ok).1 with h|h <;> rw [h] <;> decide

/-- The store after a successful write. All tickets for this local expire. -/
def installed (σ : Store) (k : Nat) (v : Value) : Store :=
  {σ with locals := σ.locals.set k v, tickets := σ.tickets.filter (·.dst != k)}

variable {σ : Store} {k : Nat}

theorem installFrame (atRoot : σ.locals[k]? = some v) (w : Value) :
    (installed σ k w).locals[k]? = some w ∧
    ∀ j, j ≠ k → (installed σ k w).locals[j]? = σ.locals[j]? := by
  have lt := (List.getElem?_eq_some_iff.mp atRoot).choose
  exact ⟨by simp [installed,lt], fun j ne => by simp [installed,List.getElem?_set_ne ne.symm]⟩

theorem readFields (atRoot : σ.locals[k]? = some (value l r s)) :
    load σ ⟨k,[.Field 0]⟩ = some (number r l.word) ∧
    load σ ⟨k,[.Field 1]⟩ = some (number s l.word) := by
  simp [load,locate,atRoot,value,resolve,get,number,Value.live,Value.every,filled,guard]

/-- First update the received field. The comparison uses the new received
    count and the old sent count, before learning the new invariant. -/
theorem setReceived (ok : recognize p i = some l)
    (atRoot : σ.locals[k]? = some (value l r s)) :
    assign σ ⟨k,[.Field 0]⟩ (number x l.word) = some (installed σ k (value l x s)) ∧
    (Valid p i (value l x s) ↔
      Data.inRange l.word x = true ∧ Data.inRange l.word s = true ∧ s ≤ x) := by
  refine ⟨?_,pair_iff ok⟩
  have lt := (List.getElem?_eq_some_iff.mp atRoot).choose
  simp only [assign,locate,atRoot]
  simp [value,resolve,get,patch,number,Value.live,Value.every,filled,
    Value.owners,Kind.owns,Store.replace,lt,installed,guard]

/-- The sent field is bounded by the received count now in the store. -/
theorem setSent (ok : recognize p i = some l)
    (atRoot : σ.locals[k]? = some (value l r s)) :
    assign σ ⟨k,[.Field 1]⟩ (number x l.word) = some (installed σ k (value l r x)) ∧
    (Valid p i (value l r x) ↔
      Data.inRange l.word r = true ∧ Data.inRange l.word x = true ∧ x ≤ r) := by
  refine ⟨?_,pair_iff ok⟩
  have lt := (List.getElem?_eq_some_iff.mp atRoot).choose
  simp only [assign,locate,atRoot]
  simp [value,resolve,get,patch,number,Value.live,Value.every,filled,
    Value.owners,Kind.owns,Store.replace,lt,installed,guard]

def maximum (l : Layout) : Int := 2 ^ Data.bits l.word - 1

theorem range (ok : recognize p i = some l) :
    Data.inRange l.word x = true ↔ 0 ≤ x ∧ x ≤ maximum l := by
  have unsigned : Data.signed l.word = false := by
    rcases (declared ok).1 with h|h <;> rw [h] <;> rfl
  simp only [Data.inRange,unsigned,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,maximum]
  omega

/-- The overflow-avoiding test used for each counter. -/
def saturate (l : Layout) (a inc : Int) :=
  if a ≤ maximum l - inc then a + inc else maximum l

def capSent (l : Layout) (s put received : Int) :=
  let next := saturate l s put
  if next ≤ received then next else received

theorem saturated (ok : recognize p i = some l) {a inc : Int}
    (old : Data.inRange l.word a = true) (add : Data.inRange l.word inc = true) :
    Data.inRange l.word (maximum l - inc) = true ∧
    (a ≤ maximum l - inc → Data.inRange l.word (a + inc) = true) ∧
    a ≤ saturate l a inc ∧ Data.inRange l.word (saturate l a inc) = true ∧
    saturate l a inc = min (a + inc) (maximum l) := by
  simp only [range ok,saturate] at *
  split <;> omega

/-- Each of two machine writes is safe, including the intermediate
    state. The old pair is checked against its decoded declaration.
    The operands are given as integers, with their machine ranges checked
    separately. This lemma does not derive those operands from a body. -/
theorem recorded (ok : recognize p i = some l) {got put : Int}
    (atRoot : σ.locals[k]? = some (value l r s))
    (prior : accepts p i (value l r s) = true)
    (received : Data.inRange l.word got = true) (sent : Data.inRange l.word put = true) :
    let a := saturate l r got
    let b := capSent l s put a
    ∃ τ υ,
      assign σ ⟨k,[.Field 0]⟩ (number a l.word) = some τ ∧
      τ.locals[k]? = some (value l a s) ∧ Valid p i (value l a s) ∧
      assign τ ⟨k,[.Field 1]⟩ (number b l.word) = some υ ∧
      υ.locals[k]? = some (value l a b) ∧ Valid p i (value l a b) ∧
      (∀ j, j ≠ k → υ.locals[j]? = σ.locals[j]?) ∧
      a = min (r + got) (maximum l) ∧ b = min (s + put) a := by
  obtain ⟨rn,sn,le⟩ := (pair_iff ok).mp ((reflects ok).mp prior)
  obtain ⟨_,_,mono,ar,ae⟩ := saturated ok rn received
  obtain ⟨_,_,_,sr,se⟩ := saturated ok sn sent
  let a := saturate l r got
  let b := capSent l s put a
  obtain ⟨step1,valid1⟩ := setReceived (x := a) ok atRoot
  obtain ⟨root1,frame1⟩ := installFrame atRoot (value l a s)
  obtain ⟨step2,valid2⟩ := setSent (x := b) ok root1
  obtain ⟨root2,frame2⟩ := installFrame root1 (value l a b)
  refine ⟨_,_,step1,root1,valid1.mpr ⟨ar,sn,Int.le_trans le mono⟩,step2,root2,
    valid2.mpr ⟨ar,?_⟩,fun j ne => (frame2 j ne).trans (frame1 j ne),ae,?_⟩
  · simp only [b,capSent,range ok] at *
    unfold a
    split <;> omega
  · rw [range ok] at ar
    change b = min (s + put) a
    dsimp only [b,capSent,a]
    split <;> omega

end Makoto.S1.Raw.Full.StatsRefinement
