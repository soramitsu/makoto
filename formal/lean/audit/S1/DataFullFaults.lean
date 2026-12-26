import DataFullWords
import DataFullConserve

/-! Exact fault conditions at values, right-hand sides and statements. An
    `invalid` answer marks a program that the validator must reject. Every
    language fault below is characterized in both directions. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

variable {s t : Store} {v x y : Value} {e : Fault} {i j n : Int} {ty u : IntTy} {op : BinOp}

/-- The type of the right operand. -/
def partner (op : BinOp) (t : IntTy) : IntTy := if shifts op then .U32 else t

theorem orderedNone : ordered op i j = none ↔ compares op = false ∨ op = .Eq ∨ op = .Ne := by
  cases op <;> simp [ordered,compares]

theorem binaryNumbers (plain : compares op = false) :
    binary op (number i ty) (number j u) =
      if u = partner op ty then (arith (Data.signed ty) (Data.bits ty) op i j).map (number · ty)
      else .error .invalid := by
  have ne : ¬(op = .Eq ∨ op = .Ne) := by cases op <;> simp_all [compares]
  have none : ordered op i j = .none := orderedNone.mpr (.inl plain)
  simp only [binary,number,if_neg ne,none,partner]
  by_cases h : u = if shifts op = true then IntTy.U32 else ty
  · simp only [if_pos h,require,h,decide_true,if_true]
    cases arith (Data.signed ty) (Data.bits ty) op i j <;> rfl
  · simp only [if_neg h,require,h,decide_false,Bool.false_eq_true,if_false]
    rfl

/-- Arithmetic on integers of the right types faults exactly outside the
    operator's domain. -/
theorem binaryFault (plain : compares op = false) :
    binary op (number i ty) (number j (partner op ty)) = .error e ↔
      Violates (Data.signed ty) (Data.bits ty) op i j e := by
  rw [binaryNumbers plain,if_pos rfl,← faults]
  cases arith (Data.signed ty) (Data.bits ty) op i j <;> simp [Except.map]

theorem binaryValue (plain : compares op = false) {r : Int} :
    binary op (number i ty) (number j (partner op ty)) = .ok (number r ty) ↔
      arith (Data.signed ty) (Data.bits ty) op i j = .ok r := by
  rw [binaryNumbers plain,if_pos rfl]
  cases arith (Data.signed ty) (Data.bits ty) op i j <;> simp [Except.map,number]

/-- Any language fault of `binary` comes from integers of the right types. -/
theorem binaryRaises (real : e ≠ .invalid) : binary op x y = .error e ↔
    ∃ i j ty, x = number i ty ∧ y = number j (partner op ty) ∧
      Violates (Data.signed ty) (Data.bits ty) op i j e := by
  constructor
  · intro bad
    by_cases plain : compares op = false
    · have whole := bad
      unfold binary at bad
      split at bad
      · rename_i eq
        rcases eq with rfl | rfl <;> simp [compares] at plain
      · split at bad
        · split at bad
          · rename_i i t _ j u
            simp only [bindError,reqError] at bad
            by_cases h : u = partner op t
            · subst h
              exact ⟨i,j,t,rfl,rfl,(binaryFault plain).mp whole⟩
            · rcases bad with ⟨_,rfl⟩ | ⟨_,ok,_⟩
              · exact (real rfl).elim
              · rw [reqOk] at ok
                exact (h (by simpa [partner] using ok)).elim
          · cases bad; exact (real rfl).elim
        · cases bad; exact (real rfl).elim
    · exfalso
      apply real
      unfold binary at bad
      split at bad
      · simp only [bindError,reqError,pureError,and_false,exists_const,or_false] at bad
        exact bad.2
      · split at bad
        · split at bad
          · simp only [bindError,reqError] at bad
            rcases bad with ⟨_,rfl⟩ | ⟨_,_,bad⟩
            · rfl
            · split at bad
              · simp only [pureError] at bad
              · rename_i eq _ _ _ _ _ _ _ _ _ none
                rcases orderedNone.mp none with h | h
                · exact (plain h).elim
                · exact (eq h).elim
          · cases bad; rfl
        · cases bad; rfl
  · rintro ⟨i,j,ty,rfl,rfl,bad⟩
    apply (binaryFault _).mpr bad
    cases e <;> simp only [Violates] at bad <;> try contradiction
    all_goals cases op <;> simp_all [compares,shifts]

theorem negation {w : Nat} (fit : Fits true w n) : ¬Fits true w (-n) ↔ 2*n = -(2:Int)^w := by
  simp only [Fits,if_true] at *
  omega

theorem unaryRaises {uop : UnOp} (real : e ≠ .invalid) : unary uop x = .error e ↔
    ∃ n ty, x = number n ty ∧ uop = .Neg ∧ Data.signed ty = true ∧ e = .overflow ∧
      ¬Fits true (Data.bits ty) (-n) := by
  constructor
  · intro bad
    unfold unary at bad
    split at bad
    · split at bad <;> cases bad
      exact (real rfl).elim
    · rename_i n t
      split at bad
      · split at bad <;> rename_i sg
        · simp only [bindError,pureError,and_false,exists_false,or_false,exactError] at bad
          exact ⟨n,t,rfl,rfl,sg,bad⟩
        · cases bad; exact (real rfl).elim
      · contradiction
      · cases bad; exact (real rfl).elim
    · cases bad; exact (real rfl).elim
  · rintro ⟨n,ty,rfl,rfl,sg,rfl,bad⟩
    simp only [unary,number,sg,if_true,bindError]
    exact .inl (exactError.mpr ⟨rfl,bad⟩)

/-- The condition under which a right-hand side faults. All operands were
    read first, from left to right. -/
def Raises (s : Store) (rv : Rvalue) (e : Fault) : Prop :=
  match rv with
  | .Unary .Neg o => ∃ n ty t, readOperand s o = some (number n ty,t) ∧
      Data.signed ty = true ∧ e = .overflow ∧ ¬Fits true (Data.bits ty) (-n)
  | .Binary op left right => ∃ i j ty t u, readOperand s left = some (number i ty,t) ∧
      readOperand t right = some (number j (partner op ty),u) ∧
      Violates (Data.signed ty) (Data.bits ty) op i j e
  | .Cast o target false => ∃ n ty t, readOperand s o = some (number n ty,t) ∧
      e = .overflow ∧ Data.inRange target n = false
  | _ => False

theorem outOfRange {n : Int} {t : IntTy} :
    Data.inRange t n = false ↔ ¬Fits (Data.signed t) (Data.bits t) n := by
  rw [← rangeEq]; simp

theorem computeRaises {rv : Rvalue} (real : e ≠ .invalid) :
    compute s rv = .error e ↔ Raises s rv e := by
  cases rv
  case Unary uop o =>
    simp only [compute,bindError,mustError,mustOk,pureError,and_false,exists_false,or_false,
      unaryRaises real]
    constructor
    · rintro (⟨_,rfl⟩ | ⟨⟨x,t⟩,read,n,ty,rfl,rfl,rest⟩)
      · exact (real rfl).elim
      · exact ⟨n,ty,t,read,rest⟩
    · intro h
      cases uop <;> simp only [Raises] at h
      obtain ⟨n,ty,t,read,rest⟩ := h
      exact .inr ⟨_,read,n,ty,rfl,rfl,rest⟩
  case Binary op left right =>
    simp only [compute,bindError,mustError,mustOk,pureError,and_false,exists_false,or_false,
      binaryRaises real,Raises]
    constructor
    · rintro (⟨_,rfl⟩ | ⟨⟨x,t⟩,one,⟨_,rfl⟩ | ⟨⟨y,u⟩,two,i,j,ty,rfl,rfl,bad⟩⟩)
      · exact (real rfl).elim
      · exact (real rfl).elim
      · exact ⟨i,j,ty,t,u,one,two,bad⟩
    · rintro ⟨i,j,ty,t,u,one,two,bad⟩
      exact .inr ⟨_,one,.inr ⟨_,two,i,j,ty,rfl,rfl,bad⟩⟩
  case Cast o target wrapping =>
    simp only [compute,bindError,mustError,mustOk]
    constructor
    · rintro (⟨_,rfl⟩ | ⟨pair,read,bad⟩)
      · exact (real rfl).elim
      · split at bad
        · simp only [bindError,pureError,and_false,exists_false,or_false,convertError] at bad
          obtain ⟨rfl,rfl,out⟩ := bad
          exact ⟨_,_,_,read,rfl,outOfRange.mpr out⟩
        · cases bad; exact (real rfl).elim
    · intro h
      cases wrapping <;> simp only [Raises] at h
      obtain ⟨n,ty,t,read,rfl,out⟩ := h
      refine .inr ⟨_,read,?_⟩
      simp only [number,bindError]
      exact .inl (convertError.mpr ⟨rfl,rfl,outOfRange.mp out⟩)
  case Len =>
    simp only [compute,bindError,mustError,Raises,iff_false]
    rintro (⟨_,rfl⟩ | ⟨_,_,bad⟩)
    · exact real rfl
    · cases bad
  case Unbox o | Unpack o =>
    simp only [compute,Raises,iff_false]
    intro bad
    split at bad
    · simp only [bindError,mustError] at bad
      rcases bad with ⟨_,rfl⟩ | ⟨_,_,bad⟩
      · exact real rfl
      · split at bad <;> cases bad; exact real rfl
    · cases bad; exact real rfl
  all_goals
    simp only [compute,bindError,mustError,reqError,pureError,Raises,iff_false,and_false,
      exists_false,or_false,exists_and_right,exists_and_left,not_or,not_and,reduceCtorEq,
      not_false_eq_true]
  all_goals
    try intros
    try contradiction
  all_goals simp_all

/-- The complete statement of when a statement faults, and with which class. -/
def Breaks (f : Func) (s : Store) (k : StmtKind) (e : Fault) : Prop :=
  match k with
  | .Let _ rv => Raises s rv e
  | .BoundsCheck dst operand q => e = .bounds ∧ checked f dst = true ∧
      ∃ i t w, readOperand s operand = some (number i .Usize,t) ∧ rowAt t q = some w ∧
        ¬(0 ≤ i ∧ i < (w.hi-w.lo : Nat))
  | .RangeCheck q lo hi a b => e = .bounds ∧ (checked f a = true ∧ checked f b = true ∧ a ≠ b) ∧
      ∃ i j t u w, readOperand s lo = some (number i .Usize,t) ∧ readOperand t hi = some (number j .Usize,u) ∧
        rowAt u q = some w ∧ ¬(0 ≤ i ∧ i ≤ j ∧ j ≤ (w.hi-w.lo : Nat))
  | .VariantCheck q k => e = .variant ∧
      ∃ root path x j, locate s q = some (root,path,x) ∧ tagOf x = some j ∧ j ≠ k
  | .Unreachable => e = .unreachable
  | _ => False

theorem branchInvalid {c : Operand} (bad : branch s c = .error e) : e = .invalid := by
  simp only [branch,bindError,mustError] at bad
  rcases bad with ⟨_,rfl⟩ | ⟨_,_,bad⟩
  · rfl
  · split at bad <;> cases bad; rfl

theorem selectInvalid {c : Operand} {ps : List Pattern} (bad : select s c ps = .error e) :
    e = .invalid := by
  simp only [select,bindError,mustError,pureError,and_false,exists_false,or_false] at bad
  rcases bad with ⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ <;> rfl

theorem performBreaks {f : Func} {k : StmtKind} (real : e ≠ .invalid) :
    perform f s k = .error e ↔ Breaks f s k e := by
  cases k
  case Let dst rv =>
    simp only [perform,bindError,mustError,pureError,and_false,exists_false,or_false,
      computeRaises real,Breaks]
    constructor
    · rintro (h | ⟨_,_,_,rfl⟩)
      · exact h
      · exact (real rfl).elim
    · exact .inl
  case Unreachable => simp [perform,Breaks,eq_comm]
  case If => simpa [perform,Breaks] using fun h => real (branchInvalid h)
  case Switch => simpa [perform,Breaks] using fun h => real (selectInvalid h)
  case VariantCheck q k =>
    simp only [perform,bindError,mustError,mustOk,reqError,pureError,and_false,exists_false,
      or_false,Breaks]
    constructor
    · rintro (⟨_,rfl⟩ | ⟨⟨root,path,x⟩,found,⟨_,rfl⟩ | ⟨j,tag,ne,rfl⟩⟩)
      · exact (real rfl).elim
      · exact (real rfl).elim
      · exact ⟨rfl,root,path,x,j,found,tag,by simpa using ne⟩
    · rintro ⟨rfl,root,path,x,j,found,tag,ne⟩
      exact .inr ⟨_,found,.inr ⟨j,tag,by simpa using ne,rfl⟩⟩
  case BoundsCheck dst operand q =>
    simp only [perform,bindError,mustError,mustOk,reqError,reqOk,Breaks]
    constructor
    · rintro (⟨_,rfl⟩ | ⟨_,fine,⟨_,rfl⟩ | ⟨pair,read,bad⟩⟩)
      · exact (real rfl).elim
      · exact (real rfl).elim
      split at bad
      · simp only [bindError,mustError,mustOk,reqError,pureError,and_false,exists_false,or_false] at bad
        rcases bad with ⟨_,rfl⟩ | ⟨w,found,⟨outside,rfl⟩ | ⟨_,_,_,rfl⟩⟩
        · exact (real rfl).elim
        · exact ⟨rfl,fine,_,_,w,read,found,by simpa using outside⟩
        · exact (real rfl).elim
      · cases bad; exact (real rfl).elim
    · rintro ⟨rfl,fine,i,t,w,read,found,outside⟩
      refine .inr ⟨(),fine,.inr ⟨_,read,?_⟩⟩
      simp only [number,found]
      exact bindError.mpr (.inr ⟨w,rfl,bindError.mpr (.inl (reqError.mpr ⟨by simpa using outside,rfl⟩))⟩)
  case RangeCheck q lo hi a b =>
    simp only [perform,measure,bindError,mustError,mustOk,reqError,reqOk,Breaks]
    constructor
    · rintro (⟨_,rfl⟩ | ⟨_,fine,⟨_,rfl⟩ | ⟨pair,first,bad⟩⟩)
      · exact (real rfl).elim
      · exact (real rfl).elim
      split at bad
      · simp only [bindError,mustError,mustOk] at bad
        rcases bad with ⟨_,rfl⟩ | ⟨pair,second,bad⟩
        · exact (real rfl).elim
        split at bad
        · simp only [bindError,mustError,mustOk,reqError,pureError,and_false,exists_false,or_false] at bad
          rcases bad with ⟨_,rfl⟩ | ⟨w,found,⟨outside,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,_,rfl⟩⟩⟩
          · exact (real rfl).elim
          · exact ⟨rfl,by simpa [and_assoc] using fine,_,_,_,_,w,first,second,found,by simpa using outside⟩
          · exact (real rfl).elim
          · exact (real rfl).elim
        · cases bad; exact (real rfl).elim
      · cases bad; exact (real rfl).elim
    · rintro ⟨rfl,fine,i,j,t,u,w,first,second,found,outside⟩
      refine .inr ⟨(),by simpa [and_assoc] using fine,.inr ⟨_,first,?_⟩⟩
      simp only [number]
      refine bindError.mpr (.inr ⟨_,mustOk.mpr second,?_⟩)
      simp only [number,found]
      exact bindError.mpr (.inr ⟨w,rfl,bindError.mpr (.inl (reqError.mpr ⟨by simpa using outside,rfl⟩))⟩)
  case Return arg =>
    cases arg <;> simp only [perform,bindError,mustError,pureError,Breaks,iff_false,
      and_false,exists_false,or_false,false_or,not_false_eq_true]
    rintro ⟨_,rfl⟩; exact real rfl
  case Assign | Drop =>
    simp only [perform,bindError,mustError,reqError,pureError,Breaks,iff_false,
      and_false,exists_false,or_false]
    simp_all
  all_goals simp [perform,Breaks,Ne.symm real]

/-- Structural equality decides equality of the whole value. -/
theorem equality (ok : binary .Eq x y = .ok v) : v = bit (decide (x = y)) := by
  simp only [binary,true_or,if_true,bindOk,reqOk,pureOk] at ok
  obtain ⟨_,_,rfl⟩ := ok
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [sameTrue])

theorem inequality (ok : binary .Ne x y = .ok v) : v = bit (decide (x ≠ y)) := by
  simp only [binary,or_true,if_true,bindOk,reqOk,pureOk] at ok
  obtain ⟨_,_,rfl⟩ := ok
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [← sameTrue])

/-- Signed and unsigned comparisons compare the represented integers. -/
theorem comparison : binary .Lt (number i ty) (number j ty) = .ok (bit (decide (i < j))) ∧
    binary .Le (number i ty) (number j ty) = .ok (bit (decide (i ≤ j))) ∧
    binary .Gt (number i ty) (number j ty) = .ok (bit (decide (i > j))) ∧
    binary .Ge (number i ty) (number j ty) = .ok (bit (decide (i ≥ j))) := by
  simp [binary,number,shifts,ordered,require,bind,Except.bind,pure,Except.pure]

#print axioms binaryFault
#print axioms binaryValue
#print axioms binaryRaises
#print axioms negation
#print axioms unaryRaises
#print axioms computeRaises
#print axioms performBreaks
#print axioms equality
#print axioms inequality
#print axioms comparison
end Makoto.S1.Raw.Full
