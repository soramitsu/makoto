import DataCallConserve

/-! The number of elements of a whole array in a slot. Only a statement that
    stores a whole value in the slot can change it. Every other statement
    leaves a hole there or an array with as many elements as before. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {l i k : Nat} {v w x y : Value} {xs vs : List Value} {s t u : Store} {q : Place} {o : Operand}
variable {slice : Bool} {path : List Nat}

/-- The slot is now empty, or its value has the kind and size it had before. -/
def Stays (l : Nat) (s t : Store) : Prop := ∀ v', t.locals[l]? = some v' →
  v'.kind = .hole ∨ ∃ v, s.locals[l]? = some v ∧ v.kind = v'.kind ∧ v.children.length = v'.children.length

theorem Stays.refl : Stays l s s := fun v at' => .inr ⟨v,at',rfl,rfl⟩

theorem Stays.trans (one : Stays l s t) (two : Stays l t u) : Stays l s u := fun v at' => by
  rcases two v at' with gap | ⟨x,at'',kind,len⟩
  · exact .inl gap
  · rcases one x at'' with gap | ⟨y,first,kind',len'⟩
    · exact .inl (kind ▸ gap)
    · exact .inr ⟨y,first,kind'.trans kind,len'.trans len⟩

theorem Same.stays (same : Same l s t) : Stays l s t := fun v at' => .inr ⟨v,by rw [← same.2]; exact at',rfl,rfl⟩

theorem putStays (ok : s.replace i x = some t) (fine : i = l → x.kind = .hole ∨
    ∃ v, s.locals[l]? = some v ∧ v.kind = x.kind ∧ v.children.length = x.children.length) : Stays l s t := by
  by_cases other : l = i
  · subst other
    intro v at'
    simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    have at'' : (s.locals.set l x)[l]? = some v := at'
    rw [List.getElem?_set] at at''
    split at at'' <;> try contradiction
    split at at'' <;> try contradiction
    cases at''
    exact fine rfl
  · exact (replaceSame other ok).stays

theorem topSame {new : Value} (write : patch path v new = some w) (more : path ≠ []) :
    v.kind = w.kind ∧ v.children.length = w.children.length := by
  cases path with
  | nil => exact absurd rfl more
  | cons i path =>
    obtain ⟨k,xs⟩ := v
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at write
    obtain ⟨_,_,_,_,rfl⟩ := write
    simp [Value.kind,Value.children]

theorem takeStays (ok : take s q slice = some (v,t)) : Stays l s t := by
  unfold take at ok
  split at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  · obtain ⟨w,found,_,_,z,changed,_,stored,rfl,rfl⟩ := ok
    refine putStays stored fun eq => ?_
    obtain ⟨slot,seen,_,low,high⟩ := rowed found
    refine .inr ⟨w.root,by rw [← eq]; exact slot,?_⟩
    by_cases top : w.path = []
    · simp only [Row.fill,top,patch,Option.some.injEq] at changed
      simp only [top,get,Option.some.injEq] at seen
      subst changed
      rw [seen]
      refine ⟨rfl,?_⟩
      simp only [Value.children,List.length_append,List.length_take,List.length_drop,List.length_replicate]
      omega
    · exact topSame changed top
  · obtain ⟨⟨owner,path,x⟩,found,_,_,z,changed,_,stored,rfl,rfl⟩ := ok
    refine putStays stored fun eq => ?_
    by_cases top : path = []
    · simp only [top,patch,Option.some.injEq] at changed
      subst changed; exact .inl rfl
    · exact .inr ⟨owner,by rw [← eq]; exact (atPlace found).1,topSame changed top⟩

theorem resolveMore {root : Nat} {q : List Proj} {acc out : List Nat} (ok : resolve s root q acc v = some out) :
    acc.length ≤ out.length ∧ (q ≠ [] → acc.length < out.length) := by
  fun_induction resolve s root q acc v
  case case1 => cases ok; exact ⟨Nat.le_refl _,absurd rfl⟩
  case case7 => contradiction
  case case3 ih =>
    have := (ih ok).1
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    exact ⟨by omega,fun _ => by omega⟩
  all_goals
    rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  case case2 =>
    obtain ⟨_,_,ok⟩ := ok
    have := (ih _ ok).1
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    exact ⟨by omega,fun _ => by omega⟩
  case case4 =>
    obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := ok
    have := (ih _ _ ok).1
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    exact ⟨by omega,fun _ => by omega⟩
  case case5 =>
    obtain ⟨_,_,_,_,ok⟩ := ok
    have := (ih _ ok).1
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    exact ⟨by omega,fun _ => by omega⟩
  case case6 =>
    obtain ⟨_,_,ok⟩ := ok
    have := (ih ok).1
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    exact ⟨by omega,fun _ => by omega⟩

theorem assignStays (part : q.localId = l → q.proj ≠ []) (ok : assign s q v = some t) : Stays l s t := by
  simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨owner,path,x⟩,found,_,_,z,changed,stored⟩ := ok
  refine putStays stored fun eq => .inr ⟨owner,by rw [← eq]; exact (atPlace found).1,topSame changed ?_⟩
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at found
  obtain ⟨_,_,_,go,_,_,rfl,rfl,rfl⟩ := found
  have := (resolveMore go).2 (part eq)
  intro none
  dsimp only at none
  rw [none] at this; exact absurd this (by simp)

theorem operandStays (ok : readOperand s o = some (v,t)) : Stays l s t := by
  cases o <;> simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  case Move => obtain ⟨_,_,_,stored,_,rfl⟩ := ok; exact putStays stored fun _ => .inl rfl
  case Copy => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  case Const => obtain ⟨_,_,_,rfl⟩ := ok; exact .refl

theorem operandsStay {os : List Operand} (ok : readAll s os = some (xs,t)) : Stays l s t := by
  induction os generalizing s xs with
  | nil => cases ok; exact .refl
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨v,u⟩,first,⟨vs,r⟩,rest,rfl,rfl⟩ := ok
    exact (operandStays first).trans (ih rest)

theorem computedStays {rv : Rvalue} (ok : compute s rv = .ok (v,t)) : Stays l s t := by
  cases rv <;> simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at ok
  case Use | Coerce => exact operandStays ok
  case Unary => obtain ⟨_,read,_,_,_,rfl⟩ := ok; exact operandStays read
  case Binary =>
    obtain ⟨_,left,_,right,_,_,_,rfl⟩ := ok
    exact (operandStays left).trans (operandStays right)
  case Cast =>
    obtain ⟨_,read,eval⟩ := ok
    split at eval <;> try contradiction
    rename_i same
    cases same
    simp only [bindOk,pureOk,Prod.mk.injEq] at eval
    obtain ⟨_,_,_,rfl⟩ := eval
    exact operandStays read
  case Load => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  case Len => obtain ⟨_,_,_,rfl⟩ := ok; exact .refl
  case Tag => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  case Repeat => obtain ⟨_,read,_,_,_,rfl⟩ := ok; exact operandStays read
  case Some => obtain ⟨_,read,_,rfl⟩ := ok; exact operandStays read
  case None => cases ok; exact .refl
  case Unbox =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨_,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval; exact (operandStays read : Stays l s _)
  case Unpack =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨_,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval; exact operandStays read
  all_goals obtain ⟨_,read,_,rfl⟩ := ok; exact operandsStay read

/-- Locals that receive a whole value. -/
def whole : StmtKind → List Nat
  | .Let d _ | .BoundsCheck d _ _ => [d]
  | .Assign q _ => if q.proj = [] then [q.localId] else []
  | .RangeCheck _ _ _ a b => [a,b]
  | .Switch _ arms => arms.flatMap fun a => named a.pattern
  | .Call dst _ _ _ => dst.toList
  | _ => []

theorem insideStays {f : Func} {k : StmtKind} {d : Full.Change} (other : l ∉ whole k)
    (ok : inside f s k = .ok d) : Stays l s d.data := by
  cases k <;> simp only [inside] at ok <;> try contradiction
  case If c _ _ =>
    simp only [Full.perform,Full.branch,bindOk,mustOk] at ok
    obtain ⟨pair,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    exact operandStays read
  case Switch c arms =>
    simp only [Full.perform,select,bindOk,mustOk,pureOk] at ok
    obtain ⟨⟨v,t⟩,read,⟨i,xs⟩,chosen,u,bound,rfl⟩ := ok
    obtain ⟨j,pat,_,found,_,split,_⟩ := picked chosen
    have clear : l ∉ xs.filterMap (·.1) := fun inside => other (by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at found
      obtain ⟨arm,at',rfl⟩ := found
      exact List.mem_flatMap.mpr ⟨arm,List.mem_of_getElem? at',partsNamed split inside⟩)
    exact (operandStays read).trans (boundSame clear bound).stays
  case While | Break | Continue | Ghost => cases ok; exact .refl
  all_goals simp only [Full.perform,write,bindOk,mustOk,pureOk,reqOk] at ok
  case Let =>
    obtain ⟨⟨x,u⟩,made,t,stored,rfl⟩ := ok
    exact (computedStays made).trans (assignSame (by simpa [whole] using other) stored).stays
  case Assign =>
    obtain ⟨_,_,⟨x,u⟩,read,t,stored,rfl⟩ := ok
    refine (operandStays read).trans (assignStays (fun eq none => other ?_) stored)
    simp [whole,none,eq]
  case Drop =>
    obtain ⟨t,dropped,rfl⟩ := ok
    simp only [dropTakes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at dropped
    obtain ⟨⟨_,u⟩,taken,rfl⟩ := dropped
    exact (takeStays taken : Stays l s u)
  case VariantCheck => obtain ⟨_,_,_,_,_,_,rfl⟩ := ok; exact .refl
  case BoundsCheck =>
    obtain ⟨_,_,_,read,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,stored,rfl⟩ := done
    exact ((operandStays read).trans (assignSame (q := ⟨_,[]⟩) (by simpa [whole] using other) stored).stays : Stays l s u)
  case RangeCheck =>
    simp only [measure,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,first,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk] at done
    obtain ⟨_,second,done⟩ := done
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,one,w,two,rfl⟩ := done
    simp only [whole,List.mem_cons,List.not_mem_nil,or_false,not_or] at other
    exact ((((operandStays first).trans (operandStays second)).trans
      (assignSame (q := ⟨_,[]⟩) other.1 one).stays).trans (assignSame (q := ⟨_,[]⟩) other.2 two).stays : Stays l s w)
  case Return arg =>
    cases arg with
    | none => cases ok; exact .refl
    | some o =>
      simp only [bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨v,t⟩,read,rfl⟩ := ok
      exact operandStays read

theorem lentStays {p : Program} {e : Nat → Bool} {looks : Loans} {back : Targets} {qs : List Param} {args : List Arg}
    (ok : lend p e s k qs args = some (vs,looks,back,t)) : Stays l s t := by
  induction qs generalizing s k args vs looks back with
  | nil =>
    cases args <;> simp only [lend,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok
    obtain ⟨_,_,_,rfl⟩ := ok; exact .refl
  | cons q qs ih =>
    cases args with
    | nil => simp [lend] at ok
    | cons a args =>
      simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨v,x,y,u,first,_,_,_,r,rest,_,_,_,rfl⟩ := ok
      refine Stays.trans ?_ (ih rest)
      unfold pass at first
      split at first <;> try contradiction
      all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at first
      · obtain ⟨_,_,read,_,_,_,rfl⟩ := first; exact operandStays read
      · obtain ⟨_,_,_,_,_,rfl⟩ := first; exact .refl
      · obtain ⟨_,_,_,_,_,_,_,rfl⟩ := first; exact .refl
      · obtain ⟨_,_,got,_,_,_,rfl⟩ := first; exact takeStays got
      · obtain ⟨_,_,_,_,_,rfl⟩ := first; exact .refl

#print axioms insideStays
#print axioms lentStays
end Makoto.S1.Raw.Full.Calls
