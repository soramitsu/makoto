import NestedLoanFixture

/-! Discharge the hypotheses of typedFinish on the decoded fixture.
Each input row ranges over all seven-byte payloads. -/
namespace Makoto.S1.Loans.Nested.Fixture
open Regions.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {g : Context} {row pair : Schema.StructDef} {types : Table}

private theorem octet (v : UInt8) : Typed types u8 (byte v) := by
  have bound := v.toNat_lt
  apply Typed.int (n := v.toNat)
  change 0 ≤ (v.toNat : Int) ∧ (v.toNat : Int) ≤ 255
  omega

private theorem two {fields : Schema.StructDef} {first second : Schema.FieldDef}
    {id : Nat} {x y : Value} (seen : types[id]? = some (.Struct fields))
    (decl : fields.fields = [first,second])
    (left : Typed types first.ty x) (right : Typed types second.ty y) :
    Typed types (.Struct id) (.record id [x,y]) := by
  refine .record seen (by rw [decl]; rfl) ?_
  intro i f field v got
  rw [decl] at field
  cases i with
  | zero => cases field; cases got; exact left
  | succ j =>
    cases j with
    | zero => cases field; cases got; exact right
    | succ => simp at field

theorem Declared.rowTyped (sig : Declared g row pair) (x : Row) :
    Typed g.types (.Struct 0) x.value := by
  apply two sig.rowTy sig.rowFields _ (octet x.flag)
  refine .array rfl ?_
  intro v mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact octet _

theorem Declared.call (sig : Declared g row pair) (copy : Bool) (x y : Row) :
    g.valid (frames copy x y).1 := by
  intro i ty v loc haveVal
  rw [localTy,← List.getElem?_map,sig.caller] at loc
  match i with
  | 0 =>
    cases loc
    have eq : (frames copy x y).1 0 = some (.record 1 [x.value,y.value]) := by cases copy <;> rfl
    cases eq.symm.trans haveVal
    exact two sig.pairTy sig.pairFields (sig.rowTyped x) (sig.rowTyped y)
  | 1 | 2 | 3 | 4 | 5 =>
    cases loc
    cases copy <;> cases haveVal <;> apply Typed.int <;> decide
  | _+6 => simp at loc

private theorem argument {l : Loan} {out : Frame} {ty : Schema.Ty} {x : Value}
    (loc : localTy g.callee l.formal = some ty) (slot : out l.formal = some x)
    (typed : Typed g.types ty x) : g.argument l out := by
  intro t y expected seen
  cases loc.symm.trans expected
  cases slot.symm.trans seen
  exact typed

theorem Declared.answers (sig : Declared g row pair) (copy : Bool) (x y : Row) :
    g.answers plan.loans (returned copy x y) := by
  have root : localTy g.caller 0 = some (.Struct 1) := by
    rw [localTy,← List.getElem?_map,sig.caller]; rfl
  have left : pair.fields[0]? = some leftField := by rw [sig.pairFields]; rfl
  have right : pair.fields[1]? = some rightField := by rw [sig.pairFields]; rfl
  have bytes : row.fields[0]? = some bytesField := by rw [sig.rowFields]; rfl
  have flag : row.fields[1]? = some flagField := by rw [sig.rowFields]; rfl
  intro l mem
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨⟨_,.Slice u8,_,root,.field sig.pairTy left
        (.field sig.rowTy bytes (.range .array)),.slice .slice,sig.argA⟩,fun _ => ?_⟩
    apply argument sig.argA (x := .array [byte (if copy then y.a else x.a),byte x.b])
    · cases copy <;> rfl
    · refine .slice ?_
      intro v h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> exact octet _
  · refine ⟨⟨_,u8,_,root,.field sig.pairTy left
        (.field sig.rowTy bytes (.index .array .here)),.direct,sig.argB⟩,fun _ => ?_⟩
    exact argument sig.argB (by cases copy <;> rfl) (octet 8)
  · refine ⟨⟨_,u8,_,root,.field sig.pairTy right
        (.field sig.rowTy flag .here),.direct,sig.argC⟩,fun _ => ?_⟩
    exact argument sig.argC (by cases copy <;> rfl) (octet 9)
  · exact ⟨⟨_,.Slice u8,_,root,.field sig.pairTy right
        (.field sig.rowTy bytes (.range .array)),.slice .slice,sig.argD⟩,fun h => nomatch h⟩

def Correct (g : Context) (f : Routine) (copy : Bool) (x y : Row) :=
  (∀ l ∈ f.plan.loans, g.argument l (frames copy x y).2) ∧
  ∃ t, g.valid t ∧ t 0 = some (output copy x y) ∧
    (∀ l ∈ f.plan.loans, read t l = expected (frames copy x y).2 (returned copy x y) l) ∧
    ∀ gs, f.plan.loans.Perm gs → f.resume (input x y) gs = some t

theorem Declared.correct (sig : Declared g row pair) (copy : Bool) (x y : Row) :
    Correct g (code copy 2 2) copy x y := by
  have init : Mixed.prepare (frames copy x y).1 plan = some (frames copy x y) :=
    by cases copy <;> rfl
  obtain ⟨args,t,complete,_,typed⟩ := typedFinish init (replies copy x y)
    (sig.call copy x y) (sig.answers copy x y) (v := .unit) (by intro _ _ h; contradiction)
  have orders (gs) (perm : plan.loans.Perm gs) :
      (code copy 2 2).resume (input x y) gs = some (Mixed.result plan t .unit) := by
    have returnedEq : run (code copy 2 2).plan.id (code copy 2 2).helper
        (frames copy x y).2 = some (returned copy x y) := invoked copy x y
    simp [Routine.resume,Routine.invoke,prepared,returnedEq]
    exact complete.orders gs perm
  refine ⟨args,_,typed,?_,complete.reads,orders⟩
  have actual := executed copy x y (.refl _)
  rw [orders _ (.refl _)] at actual
  exact actual

end Makoto.S1.Loans.Nested.Fixture
