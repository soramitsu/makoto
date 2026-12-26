import DataCallCheck

/-! The operations on vectors at the types of their declarations. Where its
    precondition holds, an operation on complete values gives complete values,
    and a slice keeps its number of elements. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {g : Func} {t ty ret : Ty} {op : HeapOp} {vs ws xs : List Value} {v x : Value}
variable {modes : List ParamMode} {tys : List Ty} {k n : Nat}

theorem declaredParts (ok : declared p g = true) : g.params.length ≤ g.locals.length ∧ Closed p g ∧ framed g = true := by
  simp only [declared,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨frame,types⟩,ret⟩,_⟩ := ok
  refine ⟨?_,⟨fun l d at' => ?_,ret⟩,frame⟩
  · simp only [framed,Bool.and_eq_true,decide_eq_true_eq] at frame
    exact frame.1.1
  · have := List.all_eq_true.mp types (d,l) (List.mk_mem_zipIdx_iff_getElem?.mpr at')
    simp only [Bool.and_eq_true] at this
    exact this.1

theorem nativeParts (ok : native p g = true) : ∃ op t, opOf g = some op ∧ declared p g = true ∧
    g.locals.length = g.params.length ∧ profile t op = some (g.params.map (·.mode),g.locals.map (·.ty),g.ret) ∧
    flat p 64 t = true ∧ (op = .VecExtendFromSlice → copies p t = true) := by
  simp only [native,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨decl,count⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i op is
  simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨t,_,⟨prof,small⟩,rest⟩ := ok
  exact ⟨op,t,is,decl,count,prof,small,by rintro rfl; exact rest⟩

/-- What an operation leaves in parameter `k`. -/
def Leaves (p : Program) (vs : List Value) (k : Nat) (m : ParamMode) (ty : Ty) (x : Value) : Prop :=
  match m with
  | .Ref => vs[k]? = some x
  | .RefMut => Has p false ty x ∧ (sliced p ty = true → ∃ v, vs[k]? = some v ∧ x.children.length = v.children.length)
  | _ => x.owners = []

theorem flatWhole (ok : flat p 64 t = true) : sliced p t = false := by
  have go : ∀ {n : Nat} {t : Ty}, flat p n t = true → ∀ e, strip p n t ≠ .Slice e := by
    intro n
    induction n with
    | zero => intro t ok e; cases t <;> simp [flat,strip] at ok ⊢
    | succ n ih =>
      intro t ok e
      cases t <;> simp only [flat,strip,ne_eq,reduceCtorEq,not_false_eq_true,Bool.false_eq_true] at ok ⊢
      rename_i i
      split at ok <;> try contradiction
      rename_i found
      simp only [found]
      exact ih ok e
  unfold sliced
  split
  · rename_i e is; exact absurd is (go ok e)
  · rfl

theorem vecOf (ok : Has p false (.Vec t) v) : ∃ i c xs, v = .node (.vec i c) xs ∧ (xs.length ≤ c ∧ c < 2^64) ∧
    ∀ x ∈ xs, Has p false t x := by
  cases ok with
  | gap no => cases no
  | vec len all => exact ⟨_,_,_,rfl,len,all⟩

theorem arrayOf (ok : Has p false (.Slice t) v) : ∃ xs, v = .node .array xs ∧ xs.length < 2^64 ∧ ∀ x ∈ xs, Has p false t x := by
  cases ok with
  | gap no => cases no
  | slice len all => exact ⟨_,rfl,len,all⟩

theorem wordOf (ok : Has p false (.Int .Usize) v) : ∃ n, word v = some n := by
  cases ok with
  | gap no => cases no
  | number ok =>
    simp only [Data.inRange,Data.signed,Bool.false_eq_true,if_false,decide_eq_true_eq] at ok
    exact ⟨_,if_pos ok.1⟩

theorem countHas (small : n < 2^64) : Has p false (.Int .Usize) (number n .Usize) := by
  refine .number ?_
  simp only [Data.inRange,Data.signed,Data.bits,Bool.false_eq_true,if_false,decide_eq_true_eq]
  omega

theorem leavesVec {i : Option Nat} {c : Nat} (len : xs.length ≤ c ∧ c < 2^64) (all : ∀ x ∈ xs, Has p false t x) :
    Leaves p vs k .RefMut (.Vec t) (.node (.vec i c) xs) := ⟨.vec len all,by simp [sliced,strip]⟩

theorem one {m0 : ParamMode} {t0 : Ty} {x0 : Value} (h0 : Leaves p vs 0 m0 t0 x0) :
    ∀ (k : Nat) x m ty, [x0][k]? = some x → [m0][k]? = some m → [t0][k]? = some ty → Leaves p vs k m ty x := by
  rintro (_ | k) x m ty a b c
  · cases a; cases b; cases c; exact h0
  · simp at a

theorem two {m0 m1 : ParamMode} {t0 t1 : Ty} {x0 x1 : Value} (h0 : Leaves p vs 0 m0 t0 x0) (h1 : Leaves p vs 1 m1 t1 x1) :
    ∀ (k : Nat) x m ty, [x0,x1][k]? = some x → [m0,m1][k]? = some m → [t0,t1][k]? = some ty → Leaves p vs k m ty x := by
  rintro (_ | _ | k) x m ty a b c
  · cases a; cases b; cases c; exact h0
  · cases a; cases b; cases c; exact h1
  · simp at a

theorem three {m0 m1 m2 : ParamMode} {t0 t1 t2 : Ty} {x0 x1 x2 : Value} (h0 : Leaves p vs 0 m0 t0 x0)
    (h1 : Leaves p vs 1 m1 t1 x1) (h2 : Leaves p vs 2 m2 t2 x2) :
    ∀ (k : Nat) x m ty, [x0,x1,x2][k]? = some x → [m0,m1,m2][k]? = some m → [t0,t1,t2][k]? = some ty → Leaves p vs k m ty x := by
  rintro (_ | _ | _ | k) x m ty a b c
  · cases a; cases b; cases c; exact h0
  · cases a; cases b; cases c; exact h1
  · cases a; cases b; cases c; exact h2
  · simp at a

/-- An operation runs where its precondition holds. Its result and what it
    leaves in exclusive parameters are complete values of their types. Shared
    parameters stay. Nothing in a value parameter owns storage afterwards. -/
theorem operateOk (sig : profile t op = some (modes,tys,ret)) (small : flat p 64 t = true)
    (copy : op = .VecExtendFromSlice → copies p t = true) (len : vs.length = tys.length)
    (good : ∀ (i : Nat) v ty, vs[i]? = some v → tys[i]? = some ty → Has p false ty v) (ask : permits op vs = true) :
    ∃ ws dead v, operate op vs = some (ws,dead,v) ∧ Has p false ret v ∧
      ∀ (k : Nat) x m ty, ws[k]? = some x → modes[k]? = some m → tys[k]? = some ty → Leaves p vs k m ty x := by
  have gone : empty.owners = [] := noLabels.2.1
  have whole := flatWhole small
  have single : ∀ {a : Ty}, tys = [a] → ∃ v, vs = [v] ∧ Has p false a v := by
    rintro a rfl
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨v,rfl,good 0 _ _ rfl rfl⟩
  have pair : ∀ {a b : Ty}, tys = [a,b] → ∃ v w, vs = [v,w] ∧ Has p false a v ∧ Has p false b w := by
    rintro a b rfl
    rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨_,_⟩⟩⟩ <;> simp at len
    exact ⟨v,w,rfl,good 0 _ _ rfl rfl,good 1 _ _ rfl rfl⟩
  have triple : ∀ {a b c : Ty}, tys = [a,b,c] → ∃ v w x, vs = [v,w,x] ∧ Has p false a v ∧ Has p false b w ∧ Has p false c x := by
    rintro a b c rfl
    rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨_,_⟩⟩⟩⟩ <;> simp at len
    exact ⟨v,w,x,rfl,good 0 _ _ rfl rfl,good 1 _ _ rfl rfl,good 2 _ _ rfl rfl⟩
  cases op <;> simp only [profile,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at sig <;> obtain ⟨rfl,rfl,rfl⟩ := sig
  case VecNew =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨_,_,_,rfl,.vec (by simp) (by simp),by simp⟩
  case VecPush =>
    obtain ⟨_,x,rfl,first,second⟩ := pair rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    simp only [permits,decide_eq_true_eq] at ask
    refine ⟨_,_,_,by simp only [operate,ask,if_true]; rfl,.unit,two (leavesVec ⟨by simp; omega,size.2⟩ fun y inside => ?_) gone⟩
    rcases List.mem_append.mp inside with old | new
    · exact all y old
    · rw [List.mem_singleton.mp new]; exact second
  case VecPop =>
    obtain ⟨_,rfl,first⟩ := single rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    cases last : xs.getLast? with
    | none => exact ⟨_,_,_,by simp only [operate,last]; rfl,.none,one (leavesVec size all)⟩
    | some x =>
      exact ⟨_,_,_,by simp only [operate,last]; rfl,.some (all x (List.mem_of_getLast? last)),
        one (leavesVec ⟨by simp; omega,size.2⟩ fun y inside => all y ((List.dropLast_sublist _).subset inside))⟩
  case VecInsert =>
    obtain ⟨_,k,x,rfl,first,second,third⟩ := triple rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    obtain ⟨j,at'⟩ := wordOf second
    simp only [permits,at',Option.all_some,decide_eq_true_eq] at ask
    refine ⟨_,_,_,by simp only [operate,at',Option.bind_eq_bind,Option.bind_some,ask,and_self,if_true]; rfl,.unit,
      three (leavesVec ⟨by simp; omega,size.2⟩ fun y inside => ?_) (wordFree at') gone⟩
    rcases List.mem_append.mp inside with old | new
    · exact all y (List.mem_of_mem_take old)
    · rcases List.mem_cons.mp new with rfl | old
      · exact third
      · exact all y (List.mem_of_mem_drop old)
  case VecRemove =>
    obtain ⟨_,k,rfl,first,second⟩ := pair rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    obtain ⟨j,at'⟩ := wordOf second
    simp only [permits,at',Option.all_some,decide_eq_true_eq] at ask
    exact ⟨_,_,_,by simp only [operate,at',Option.bind_eq_bind,Option.bind_some,List.getElem?_eq_getElem ask]; rfl,
      all _ (List.getElem_mem ask),
      two (leavesVec ⟨Nat.le_trans (List.length_eraseIdx_le ..) size.1,size.2⟩ fun y inside => all y (List.mem_of_mem_eraseIdx inside))
        (wordFree at')⟩
  case VecSwapRemove =>
    obtain ⟨_,k,rfl,first,second⟩ := pair rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    obtain ⟨j,at'⟩ := wordOf second
    simp only [permits,at',Option.all_some,decide_eq_true_eq] at ask
    have last : xs.getLast? = some (xs[xs.length-1]'(by omega)) :=
      List.getLast?_eq_getElem?.trans (List.getElem?_eq_getElem (by omega))
    refine ⟨_,_,_,by simp only [operate,at',Option.bind_eq_bind,Option.bind_some,List.getElem?_eq_getElem ask,last]; rfl,
      all _ (List.getElem_mem ask),two (leavesVec ⟨by simp; omega,size.2⟩ fun y inside => ?_) (wordFree at')⟩
    rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact all y ((List.dropLast_sublist _).subset old)
    · exact all _ (List.getElem_mem _)
  case VecTruncate =>
    obtain ⟨_,k,rfl,first,second⟩ := pair rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    obtain ⟨j,at'⟩ := wordOf second
    exact ⟨_,_,_,by simp only [operate,at',Option.bind_eq_bind,Option.bind_some]; rfl,.unit,
      two (leavesVec ⟨by simp; omega,size.2⟩ fun y inside => all y (List.mem_of_mem_take inside)) (wordFree at')⟩
  case VecExtendFromSlice =>
    obtain ⟨_,_,rfl,first,second⟩ := pair rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    obtain ⟨ys,rfl,_,each⟩ := arrayOf second
    simp only [permits,decide_eq_true_eq] at ask
    have free : ys.flatMap Value.owners = [] := List.flatMap_eq_nil_iff.mpr fun y inside => freeOwners (copy rfl) (each y inside)
    refine ⟨_,_,_,by simp only [operate,ask,free,and_self,if_true]; rfl,.unit,
      two (leavesVec ⟨by simp; omega,size.2⟩ fun y inside => ?_) rfl⟩
    exact (List.mem_append.mp inside).elim (all y) (each y)
  case VecReverse =>
    obtain ⟨_,rfl,first⟩ := single rfl
    obtain ⟨xs,rfl,size,all⟩ := arrayOf first
    exact ⟨_,_,_,rfl,.unit,one ⟨.slice (by simpa using size) fun y inside => all y (List.mem_reverse.mp inside),
      fun _ => ⟨_,rfl,by simp [Value.children]⟩⟩⟩
  case VecCapacity =>
    obtain ⟨_,rfl,first⟩ := single rfl
    obtain ⟨i,c,xs,rfl,size,all⟩ := vecOf first
    exact ⟨_,_,_,rfl,countHas size.2,one rfl⟩
  case SliceSwap =>
    obtain ⟨_,a,b,rfl,first,second,third⟩ := triple rfl
    obtain ⟨xs,rfl,size,all⟩ := arrayOf first
    obtain ⟨i,at'⟩ := wordOf second
    obtain ⟨j,at2⟩ := wordOf third
    simp only [permits,at',at2,Option.all_some,Bool.and_eq_true,decide_eq_true_eq] at ask
    refine ⟨_,_,_,by simp only [operate,at',at2,Option.bind_eq_bind,Option.bind_some,List.getElem?_eq_getElem ask.1,
        List.getElem?_eq_getElem ask.2]; rfl,.unit,
      three ⟨.slice (by simpa using size) fun y inside => ?_,fun _ => ⟨_,rfl,by simp [Value.children]⟩⟩ (wordFree at') (wordFree at2)⟩
    rcases List.mem_or_eq_of_mem_set inside with inside | rfl
    · rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact all y old
      · exact all _ (List.getElem_mem _)
    · exact all _ (List.getElem_mem _)
  case MemReplace =>
    obtain ⟨x,y,rfl,first,second⟩ := pair rfl
    exact ⟨_,_,_,rfl,first,two ⟨second,by simp [whole]⟩ gone⟩
  case MemSwap =>
    obtain ⟨x,y,rfl,first,second⟩ := pair rfl
    exact ⟨_,_,_,rfl,.unit,two ⟨second,by simp [whole]⟩ ⟨first,by simp [whole]⟩⟩

#print axioms nativeParts
#print axioms operateOk
end Makoto.S1.Raw.Full.Calls
