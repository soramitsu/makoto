import DataCallPlaces

/-! Arguments for ordinary calls under StaticFlow. Retain the original
    value rule and checked shared places. A read-only list may also use
    literal byte slices. It reads each operand from the same caller store. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f g : Func} {st u : St} {s : Store} {k : Nat}
  {qs : List Param} {args : List Arg} {a : Arg} {mode : ParamMode} {ty : Schema.Ty}

private def readOnly (p : Schema.Program) (f : Func) (st : St) (ty : Schema.Ty) :
    ParamMode → Arg → Bool
  | .Value,.Value o =>
    (Calls.moved o).isEmpty && (Static.operand p f st o).any fun x => decide (x.1 = ty)
  | .Ref,.Shared q =>
    (spot p f st q).any fun t => st.ready q && Calls.suits p true t ty
  | .Ref,.Const i => decide (ty = .Slice (.Int .U8)) && (Constant.bytes p i).isSome
  | _,_ => false

private def readOnlyArgs (p : Schema.Program) (f : Func) (st : St) (g : Func) :
    Nat → List Param → List Arg → Bool
  | _,[],[] => true
  | j,q::qs,b::bs => (g.locals[j]?).any fun d =>
    readOnly p f st d.ty q.mode b && readOnlyArgs p f st g (j+1) qs bs
  | _,_,_ => false

/-- A body taking no exclusive parameters can borrow ordinary places
    under the existing loan rule. For lists containing byte constants,
    also allow reads that leave the caller's store unchanged. -/
def borrow : Calls.Rule := fun p f st g args =>
  match Calls.values p f st g args with
  | some u => some u
  | none => do
    guard (Calls.mutsOf g).isEmpty
    if g.body.isSome && readOnlyArgs p f st g 0 g.params args then return st
    Calls.sure p f st g args

theorem ofValues (ok : Calls.values p f st g args = some u) : borrow p f st g args = some u := by
  simp [borrow,ok]

private theorem routes (ok : borrow p f st g args = some u) :
    Calls.mutsOf g = [] ∧ (Calls.values p f st g args = some u ∨
      Calls.sure p f st g args = some u ∨
      (g.body.isSome = true ∧ readOnlyArgs p f st g 0 g.params args = true) ∧ st = u) := by
  unfold borrow at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨?_,.inl h⟩
    simp only [Calls.values,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at h
    obtain ⟨_,_,_,_,_,_,⟨modes,_⟩,_⟩ := h
    exact Calls.noParams (by simpa using modes) (by simp)
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,List.isEmpty_iff] at ok
    obtain ⟨_,back,ok⟩ := ok
    refine ⟨back,.inr ?_⟩
    split at ok
    · rename_i t
      exact .inr ⟨Bool.and_eq_true_iff.mp t,Option.some.inj ok⟩
    · exact .inl ok

theorem noBack (ok : borrow p f st g args = some u) : Calls.mutsOf g = [] := (routes ok).1

private theorem one (m : Models p f st s) (ok : readOnly p f st ty mode a = true) :
    ∃ v looks, Calls.pass p (sliced p ty) s k mode a = some (v,looks,[],s) ∧
      Has p false ty v ∧ looks.map (·.1) = (if mode = .Ref then [k] else []) ∧
      ∀ j q, (j,some q) ∈ looks → j = k ∧ Full.view s q (sliced p ty) = some v := by
  cases mode <;> cases a <;> simp only [readOnly,Bool.and_eq_true,Option.any_eq_true,
    decide_eq_true_eq,Option.isSome_iff_exists,Bool.false_eq_true] at ok
  case Value.Value o =>
    obtain ⟨still,⟨t,w⟩,first,rfl⟩ := ok
    obtain ⟨v,t,read,good,_⟩ := operandOk m first
    have same : t = s := by
      cases o <;> simp only [Calls.moved,List.isEmpty_cons,Bool.false_eq_true] at still
      all_goals
        simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at read
        grind
    subst t
    exact ⟨v,[],by simp [Calls.pass,read],good,rfl,by simp⟩
  case Ref.Shared q =>
    obtain ⟨t,place,ready,suit⟩ := ok
    obtain ⟨_,x,sees,good⟩ := Calls.shows m place (Calls.suited suit) ready
    have read := Calls.viewsAt sees (hasLive good)
    exact ⟨x,[(k,some q)],by simp [Calls.pass,read],good,rfl,by simp [read]⟩
  case Ref.Const i =>
    obtain ⟨rfl,xs,b⟩ := ok
    exact ⟨Constant.value xs,[(k,none)],by simp [Calls.pass,sliced,strip,guard,b],
      Constant.typed b,rfl,by simp⟩

private theorem many (m : Models p f st s) (ok : readOnlyArgs p f st g k qs args = true) :
    ∃ vs looks, Calls.lend p (Calls.elems p g) s k qs args = some (vs,looks,[],s) ∧
      looks.map (·.1) = Calls.params .Ref k qs ∧
      (∀ (i : Nat) v d, vs[i]? = some v → g.locals[k+i]? = some d → Has p false d.ty v) ∧
      ∀ j q, (j,some q) ∈ looks → ∃ i, j = k+i ∧ Full.view s q (Calls.elems p g j) = vs[i]? := by
  induction qs generalizing k args with
  | nil =>
    cases args <;> try contradiction
    exact ⟨[],[],rfl,rfl,by simp,by simp⟩
  | cons q qs ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [readOnlyArgs,Option.any_eq_true,Bool.and_eq_true] at ok
      obtain ⟨d,slot,read,rest⟩ := ok
      have flag := Calls.elemsAt (p := p) slot
      obtain ⟨v,first,pass,good,keys,saw⟩ := one (k := k) m read
      obtain ⟨vs,later,lend,views,types,see⟩ := ih rest
      refine ⟨v::vs,first++later,by simp [Calls.lend,flag,pass,lend],?_,?_,?_⟩
      · rw [List.map_append,keys,views,Calls.params]
        split <;> simp
      · intro i w e at' decl
        cases i with
        | zero => simp at at'; subst at'; rw [Nat.add_zero,slot] at decl; cases decl; exact good
        | succ i => exact types i w e (by simpa using at') (by rw [← decl]; congr 1; omega)
      · intro j r inside
        rcases List.mem_append.mp inside with hit | hit
        · obtain ⟨rfl,read⟩ := saw j r hit
          exact ⟨0,rfl,by rw [flag]; exact read⟩
        · obtain ⟨i,eq,read⟩ := see j r hit
          exact ⟨i+1,by omega,by simpa using read⟩

theorem borrowLend : Calls.Lends borrow fun _ _ _ _ _ => True where
  asks := by
    intro p f g st u s args nat ok _
    rcases (routes ok).2 with val | sure | ⟨⟨body,_⟩,_⟩
    · exact Calls.valuesLend.asks nat val trivial
    · exact Calls.sureLend.asks nat sure trivial
    · intro op _ _ _ _ is _
      rw [Calls.opBody is] at body
      contradiction
  ok := by
    intro p f g st u s args closed ty model frame ok clear _
    obtain ⟨back,val | sure | ⟨⟨_,read⟩,rfl⟩⟩ := routes ok
    · exact Calls.valuesLend.ok closed ty model frame val clear trivial
    · exact Calls.sureLend.ok closed ty model frame sure clear trivial
    obtain ⟨vs,looks,lent,keys,types,views⟩ := many model read
    refine ⟨vs,looks,[],s,lent,?_,keys,back.symm,fun i v d at' decl =>
      types i v d at' (by simpa using decl),shaped closed model,?_⟩
    · refine List.all_eq_true.mpr fun ⟨j,q⟩ hit => ?_
      cases q with
      | none => rfl
      | some r =>
        obtain ⟨i,rfl,see⟩ := views j r hit
        simpa using see
    · intro outs returns
      obtain rfl : outs = [] := by simpa using returns.1
      exact ⟨s,rfl,model,fun _ _ _ _ => .refl⟩

#print axioms ofValues
#print axioms noBack
#print axioms borrowLend
end Makoto.S1.HostLive.StaticFlow
