import DataCallFrame

/-! Every primitive conserves box identities over the whole stack. A shared
    parameter repeats identities that the caller still owns, so its slot does
    not count, and no statement can change it. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

variable {i a l n : Nat} {v w x : Value} {xs ys vs : List Value} {s t u r : Store}
variable {q : Place} {o : Operand} {views : List Nat}

theorem need {b : Bool} : (guard (b = true) : Option Unit) = some () ↔ b = true := by
  cases b <;> simp [guard]

theorem guarded {c : Prop} [Decidable c] {z : Unit} : (guard c : Option Unit) = some z ↔ c := by
  by_cases h : c <;> simp [guard,h]

theorem outside (xs : List Nat) : ∃ l, l ∉ xs := by
  suffices h : ∃ n, ∀ x ∈ xs, x < n from ⟨h.choose,fun i => Nat.lt_irrefl _ (h.choose_spec _ i)⟩
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,low⟩ := ih
    exact ⟨n+x+1,fun y h => by
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := low y h; omega⟩

/-! Which slots a statement changes. -/

def Same (l : Nat) (s t : Store) : Prop := t.locals.length = s.locals.length ∧ t.locals[l]? = s.locals[l]?

theorem Same.refl : Same l s s := ⟨rfl,rfl⟩
theorem Same.trans (one : Same l s t) (two : Same l t u) : Same l s u :=
  ⟨two.1.trans one.1,two.2.trans one.2⟩

theorem replaceSame (other : l ≠ i) (ok : s.replace i x = some t) : Same l s t := by
  simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  exact ⟨by simp,by simp [List.getElem?_set_ne (Ne.symm other)]⟩

theorem replaceLength (ok : s.replace i x = some t) : t.locals.length = s.locals.length := by
  simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  simp

theorem assignSame (other : l ≠ q.localId) (ok : assign s q v = some t) : Same l s t := by
  simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,stored⟩ := ok
  exact replaceSame other stored

variable {slice : Bool} {e : Nat → Bool}

theorem takeSame (other : l ≠ q.localId) (ok : take s q slice = some (v,t)) : Same l s t := by
  obtain ⟨_,stored⟩ := takeStored ok
  exact replaceSame other stored

theorem giveSame (other : l ≠ q.localId) (ok : give s q v = some t) : Same l s t := by
  obtain ⟨_,stored⟩ := giveStored ok
  exact replaceSame other stored

theorem dropSame (other : l ≠ q.localId) (ok : dropAt s q = some t) : Same l s t := by
  simp only [dropTakes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,u⟩,taken,rfl⟩ := ok
  exact (takeSame other taken : Same l s u)

theorem operandSame (other : l ∉ moved o) (ok : readOperand s o = some (v,t)) : Same l s t := by
  cases o <;> simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  case Move i =>
    obtain ⟨_,_,_,stored,_,rfl⟩ := ok
    exact replaceSame (by simpa [moved] using other) stored
  case Copy => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  case Const => obtain ⟨_,_,_,rfl⟩ := ok; exact .refl

theorem operandsSame {os : List Operand} (other : l ∉ os.flatMap moved)
    (ok : readAll s os = some (xs,t)) : Same l s t := by
  induction os generalizing s xs with
  | nil => cases ok; exact .refl
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨v,u⟩,first,⟨vs,r⟩,rest,rfl,rfl⟩ := ok
    simp only [List.flatMap_cons,List.mem_append,not_or] at other
    exact (operandSame other.1 first).trans (ih other.2 rest)

theorem computedSame {rv : Rvalue} (other : l ∉ taken rv) (ok : compute s rv = .ok (v,t)) : Same l s t := by
  cases rv <;> simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at ok <;>
    simp only [taken,List.mem_append,not_or] at other
  case Use | Coerce => exact operandSame other ok
  case Unary => obtain ⟨_,read,_,_,_,rfl⟩ := ok; exact operandSame other read
  case Binary =>
    obtain ⟨_,left,_,right,_,_,_,rfl⟩ := ok
    exact (operandSame other.1 left).trans (operandSame other.2 right)
  case Cast =>
    obtain ⟨_,read,eval⟩ := ok
    split at eval <;> try contradiction
    rename_i same
    cases same
    simp only [bindOk,pureOk,Prod.mk.injEq] at eval
    obtain ⟨_,_,_,rfl⟩ := eval
    exact operandSame other read
  case Load => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  case Len =>
    obtain ⟨_,_,_,rfl⟩ := ok
    exact .refl
  case Tag => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  case Repeat => obtain ⟨_,read,_,_,_,rfl⟩ := ok; exact operandSame other read
  case Some => obtain ⟨_,read,_,rfl⟩ := ok; exact operandSame other read
  case None => cases ok; exact .refl
  case Unbox =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨_,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval; exact (operandSame other read : Same l s _)
  case Unpack =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨_,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval; exact operandSame other read
  all_goals obtain ⟨_,read,_,rfl⟩ := ok; exact operandsSame other read

theorem boundSame {ps : List Part} (other : l ∉ ps.filterMap (·.1)) (ok : bindAll s ps = some t) :
    Same l s t := by
  induction ps generalizing s with
  | nil => cases ok; exact .refl
  | cons part ps ih =>
    obtain ⟨b,x⟩ := part
    cases b with
    | none => exact ih (by simpa using other) ok
    | some k =>
      simp only [bindAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨u,first,rest⟩ := ok
      simp only [List.filterMap_cons,List.mem_cons,not_or] at other
      exact (assignSame other.1 first).trans (ih other.2 rest)

theorem zipNames {bs : List (Option Nat)} {xs : List Value} (inside : l ∈ (bs.zip xs).filterMap (·.1)) :
    l ∈ bs.filterMap id := by
  simp only [List.mem_filterMap,Prod.exists] at inside ⊢
  obtain ⟨b,x,both,eq⟩ := inside
  exact ⟨b,(List.of_mem_zip both).1,eq⟩

theorem partsNamed {pat : Pattern} {ps : List Part} (ok : parts pat v = some ps)
    (inside : l ∈ ps.filterMap (·.1)) : l ∈ named pat := by
  unfold parts at ok
  split at ok
  · rename_i b k x
    cases ok
    cases b <;> simp_all [named]
  · split at ok <;> try contradiction
    cases ok
    exact zipNames inside
  · cases ok; simp at inside

theorem insideSame {f : Func} {k : StmtKind} {d : Full.Change} (other : l ∉ touched k)
    (ok : inside f s k = .ok d) : Same l s d.data := by
  cases k <;> simp only [inside] at ok <;> try contradiction
  case If c _ _ =>
    simp only [Full.perform,Full.branch,bindOk,mustOk] at ok
    obtain ⟨pair,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    exact operandSame other read
  case Switch c arms =>
    simp only [Full.perform,select,bindOk,mustOk,pureOk] at ok
    obtain ⟨⟨v,t⟩,read,⟨i,xs⟩,chosen,u,bound,rfl⟩ := ok
    simp only [touched,List.mem_append,not_or] at other
    obtain ⟨j,pat,_,found,_,split,_⟩ := picked chosen
    have clear : l ∉ xs.filterMap (·.1) := fun inside => other.2 (by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at found
      obtain ⟨arm,at',rfl⟩ := found
      exact List.mem_flatMap.mpr ⟨arm,List.mem_of_getElem? at',partsNamed split inside⟩)
    have one := operandSame other.1 read
    have two := boundSame clear bound
    exact ⟨two.1.trans one.1,two.2.trans one.2⟩
  case While | Break | Continue | Ghost => cases ok; exact .refl
  all_goals simp only [Full.perform,write,bindOk,mustOk,pureOk,reqOk] at ok
  case Let =>
    obtain ⟨⟨x,u⟩,made,t,stored,rfl⟩ := ok
    simp only [touched,List.mem_cons,not_or] at other
    exact (computedSame other.2 made).trans (assignSame other.1 stored)
  case Assign =>
    obtain ⟨_,_,⟨x,u⟩,read,t,stored,rfl⟩ := ok
    simp only [touched,List.mem_cons,not_or] at other
    exact (operandSame other.2 read).trans (assignSame other.1 stored)
  case Drop =>
    obtain ⟨t,dropped,rfl⟩ := ok
    exact dropSame (by simpa [touched] using other) dropped
  case VariantCheck => obtain ⟨_,_,_,_,_,_,rfl⟩ := ok; exact .refl
  case BoundsCheck =>
    obtain ⟨_,_,_,read,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,stored,rfl⟩ := done
    simp only [touched,List.mem_cons,not_or] at other
    exact ((operandSame other.2 read).trans (assignSame (q := ⟨_,[]⟩) other.1 stored) : Same l s u)
  case RangeCheck =>
    simp only [measure,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,first,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk] at done
    obtain ⟨_,second,done⟩ := done
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,one,w,two,rfl⟩ := done
    simp only [touched,List.mem_cons,List.mem_append,not_or] at other
    exact ((((operandSame other.2.2.1 first).trans (operandSame other.2.2.2 second)).trans
      (assignSame (q := ⟨_,[]⟩) other.1 one)).trans (assignSame (q := ⟨_,[]⟩) other.2.1 two) : Same l s w)
  case Return arg =>
    cases arg with
    | none => cases ok; exact .refl
    | some o =>
      simp only [bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨v,t⟩,read,rfl⟩ := ok
      exact operandSame other read

/-! Counting the slots that are not shared. -/

def shared (views : List Nat) (n : Nat) (xs : List Value) : List Nat :=
  (xs.zipIdx n).flatMap fun (v,i) => if views.contains i then v.owners else []

theorem splitCount : (xs.flatMap Value.owners).count a = (seen views n xs).count a + (shared views n xs).count a := by
  induction xs generalizing n with
  | nil => simp [seen,shared]
  | cons x xs ih =>
    have rest := ih (n := n+1)
    simp only [seen,shared,List.zipIdx_cons,List.flatMap_cons,List.count_append] at rest ⊢
    split <;> simp only [List.count_nil] <;> omega

theorem sharedSame (len : ys.length = xs.length)
    (same : ∀ i, views.contains (n+i) = true → ys[i]? = xs[i]?) : shared views n ys = shared views n xs := by
  induction xs generalizing n ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have rest := ih (n := n+1) (ys := ys) (by simpa using len) fun i h => by
        simpa using same (i+1) (by rwa [show n+(i+1) = n+1+i by omega])
      simp only [shared,List.zipIdx_cons,List.flatMap_cons] at rest ⊢
      rw [rest]
      split
      · rename_i h
        have := same 0 (by simpa using h)
        simp at this
        rw [this]
      · rfl

theorem seenSub : (seen views n xs).Sublist (xs.flatMap Value.owners) := by
  induction xs generalizing n with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [seen,List.zipIdx_cons,List.flatMap_cons]
    split
    · exact (List.nil_sublist _).append ih
    · exact (List.Sublist.refl _).append ih

/-- An activation counts what its store has retired and its own slots. -/
def Act.count (a : Nat) (x : Act) : Nat := x.store.retired.count a + x.ids.count a

theorem actCount {x : Act} : x.store.inventory.count a = x.count a + (shared x.views 0 x.store.locals).count a := by
  rw [inventoryCount,Act.count,Store.ids,splitCount (views := x.views) (n := 0)]
  simp only [Act.ids]
  omega

/-- A change that leaves the shared slots alone moves the same identities in
    the count of the activation as in the whole store. -/
theorem kept {x : Act} {m k : Nat} (len : t.locals.length = x.store.locals.length)
    (clear : ∀ i ∈ x.views, t.locals[i]? = x.store.locals[i]?)
    (sum : t.inventory.count a + m = x.store.inventory.count a + k) :
    ({x with store := t} : Act).count a + m = x.count a + k := by
  have one := actCount (a := a) (x := {x with store := t})
  have two := actCount (a := a) (x := x)
  have eq : shared x.views 0 t.locals = shared x.views 0 x.store.locals :=
    sharedSame len fun i h => clear i (by simpa using h)
  simp only [eq] at one
  omega

/-! Arguments. -/

variable {k : Nat} {looks : Loans} {back : Targets}

theorem scratchFree (n : Nat) : (scratchBytes n).owners = [] := by
  rw [scratchBytes,Value.owners]
  simp only [Kind.owns,List.nil_append,List.flatMap_eq_nil_iff]
  intro v h
  have eq := List.eq_of_mem_replicate h
  simp [eq,number,Value.owners,Kind.owns]

theorem passed {p : Program} {m : ParamMode} {arg : Arg} (ok : pass p slice s k m arg = some (v,looks,back,t)) :
    (∀ l, l ∉ claimed arg → Same l s t) ∧ t.retired = s.retired ∧ (∀ e ∈ looks, e.1 = k) ∧
    ∀ a, t.inventory.count a + (if looks.isEmpty then v.owners.count a else 0) = s.inventory.count a := by
  unfold pass at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Prod.exists] at ok
  · obtain ⟨_,_,read,rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨fun l h => operandSame h read,(operandCount 0 read).2,by simp,
      fun a => by simpa using (operandCount a read).1⟩
  · obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨fun l _ => .refl,rfl,by simp,by simp⟩
  · obtain ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨fun l _ => .refl,rfl,by simp,by simp⟩
  · obtain ⟨_,_,got,rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨fun l h => takeSame (by simpa [claimed] using h) got,(takeCount 0 got).2,by simp,
      fun a => by simpa using (takeCount a got).1⟩

  · obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨fun l _ => .refl,rfl,by simp,by simp [scratchFree]⟩

theorem seenDrop {more : List Nat} (low : ∀ j ∈ more, j < n) :
    seen (more ++ views) n xs = seen views n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (n := n+1) fun j h => Nat.lt_succ_of_lt (low j h)
    simp only [seen,List.zipIdx_cons,List.flatMap_cons] at rest ⊢
    rw [rest]
    have : n ∉ more := fun h => Nat.lt_irrefl _ (low n h)
    simp [this]

theorem lent {p : Program} {qs : List Param} {args : List Arg} (ok : lend p e s k qs args = some (vs,looks,back,t)) :
    (∀ l, l ∉ args.flatMap claimed → Same l s t) ∧ t.retired = s.retired ∧ (∀ e ∈ looks, k ≤ e.1) ∧
    ∀ a, t.inventory.count a + (seen (looks.map (·.1)) k vs).count a = s.inventory.count a := by
  induction qs generalizing s k args vs looks back with
  | nil =>
    cases args <;> simp only [lend,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨fun _ _ => .refl,rfl,by simp,by simp [seen]⟩
  | cons q qs ih =>
    cases args with
    | nil => simp [lend] at ok
    | cons arg args =>
      simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨v,x,y,u,first,ws,xs,ys,r,rest,rfl,rfl,rfl,rfl⟩ := ok
      obtain ⟨same,old,low,sum⟩ := passed first
      obtain ⟨same',old',low',sum'⟩ := ih rest
      refine ⟨fun l h => ?_,old'.trans old,fun e h => ?_,fun a => ?_⟩
      · simp only [List.flatMap_cons,List.mem_append,not_or] at h
        exact (same l h.1).trans (same' l h.2)
      · rcases List.mem_append.mp h with h | h
        · exact Nat.le_of_eq (low e h).symm
        · exact Nat.le_of_succ_le (low' e h)
      · have one := sum a
        have two := sum' a
        have far : seen (x.map (·.1) ++ xs.map (·.1)) (k+1) ws = seen (xs.map (·.1)) (k+1) ws :=
          seenDrop fun j h => by
            obtain ⟨e,h',rfl⟩ := List.mem_map.mp h
            rw [low e h']; exact Nat.lt_succ_self _
        have near : k ∉ xs.map (·.1) := fun h => by
          obtain ⟨e,h,eq⟩ := List.mem_map.mp h
          have := low' e h
          omega
        have step : seen (x.map (·.1) ++ xs.map (·.1)) k (v::ws) =
            (if (x.map (·.1) ++ xs.map (·.1)).contains k then [] else v.owners) ++ seen (x.map (·.1) ++ xs.map (·.1)) (k+1) ws := by
          simp [seen,List.zipIdx_cons]
        rw [List.map_append,step,far,List.count_append]
        cases x with
        | nil =>
          simp only [List.isEmpty_nil,if_true] at one
          simp only [List.map_nil,List.nil_append,List.contains_eq_mem,near,decide_false,Bool.false_eq_true,if_false]
          omega
        | cons e x =>
          have : e.1 = k := low e (by simp)
          simp only [List.isEmpty_cons,Bool.false_eq_true,if_false] at one
          simp only [List.map_cons,List.cons_append,this,List.contains_cons,BEq.rfl,Bool.true_or,if_true,List.count_nil]
          omega

theorem seenPad {m : Nat} : seen views n (xs ++ List.replicate m empty) = seen views n xs := by
  simp only [seen,List.zipIdx_append,List.flatMap_append]
  have h : ((List.replicate m empty).zipIdx (n+xs.length)).flatMap
      (fun (v,i) => if views.contains i then [] else v.owners) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun ⟨v,i⟩ inside => ?_
    have := (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp inside).2
    rw [List.eq_of_mem_replicate (List.mem_of_getElem? this)]
    simp only [noHole,ite_self]
  rw [h,List.append_nil]

/-! Return. -/

variable {outs : List (Option Place × Value)}

theorem collected (ok : collect views back t = some (outs,r)) :
    (∀ l ∈ views, Same l t r) ∧ r.locals.length = t.locals.length ∧ r.retired = t.retired ∧
    ∀ a, r.inventory.count a + (outs.flatMap (·.2.owners)).count a = t.inventory.count a := by
  induction back generalizing t outs with
  | nil => cases ok; exact ⟨fun _ _ => .refl,rfl,rfl,by simp⟩
  | cons e back ih =>
    obtain ⟨k,q⟩ := e
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Prod.exists] at ok
    obtain ⟨_,free,v,u,got,vs,w,rest,rfl,rfl⟩ := ok
    obtain ⟨same,len,old,sum⟩ := ih rest
    have ne : ∀ l ∈ views, l ≠ k := fun l h eq => by subst eq; simp_all
    have len' : u.locals.length = t.locals.length := by
      obtain ⟨_,stored⟩ := takeStored got
      exact replaceLength stored
    refine ⟨fun l h => (takeSame (q := ⟨k,[]⟩) (ne l h) got).trans (same l h),len.trans len',old.trans (takeCount 0 got).2,fun a => ?_⟩
    have one := (takeCount a got).1
    have two := sum a
    simp only [List.flatMap_cons,List.count_append]
    omega

theorem giveLength (ok : give s q v = some t) : t.locals.length = s.locals.length := by
  obtain ⟨_,stored⟩ := giveStored ok
  exact replaceLength stored

theorem assignLength (ok : assign s q v = some t) : t.locals.length = s.locals.length := by
  simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,stored⟩ := ok
  exact replaceLength stored

theorem restored (ok : restore views outs s = some t) :
    (∀ l ∈ views, Same l s t) ∧ t.locals.length = s.locals.length ∧ t.retired = s.retired ∧
    ∀ a, t.inventory.count a = s.inventory.count a + (outs.flatMap (·.2.owners)).count a := by
  induction outs generalizing s with
  | nil => cases ok; exact ⟨fun _ _ => .refl,rfl,rfl,by simp⟩
  | cons e outs ih =>
    obtain ⟨q,v⟩ := e
    cases q with
    | none =>
      simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,List.isEmpty_iff] at ok
      obtain ⟨_,free,rest⟩ := ok
      simpa [free] using ih rest
    | some q =>
    simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨_,free,u,first,rest⟩ := ok
    obtain ⟨same,len,old,sum⟩ := ih rest
    have ne : ∀ l ∈ views, l ≠ q.localId := fun l h eq => by subst eq; simp_all
    refine ⟨fun l h => (giveSame (ne l h) first).trans (same l h),len.trans (giveLength first),
      old.trans (giveCount 0 first).2,fun a => ?_⟩
    have one := (giveCount a first).1
    have two := sum a
    simp only [List.flatMap_cons,List.count_append]
    omega

theorem resulted {dst : Option Nat} (ok : result views s v dst = some t) :
    (∀ l ∈ views, Same l s t) ∧ t.locals.length = s.locals.length ∧ t.retired = s.retired ∧
    ∀ a, t.inventory.count a = s.inventory.count a + v.owners.count a := by
  cases dst <;> simp only [result,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq] at ok
  case none =>
    obtain ⟨_,rfl,rfl⟩ := ok
    exact ⟨fun _ _ => .refl,rfl,rfl,by simp [Value.owners,Kind.owns]⟩
  case some d =>
    obtain ⟨_,free,stored⟩ := ok
    have ne : ∀ l ∈ views, l ≠ d := fun l h eq => by subst eq; simp_all
    exact ⟨fun l h => assignSame (q := ⟨d,[]⟩) (ne l h) stored,assignLength stored,(assignCount 0 stored).2,
      fun a => (assignCount a stored).1⟩

theorem resumed {up : Act} {dst : Option Nat} (ok : resume up dst outs v = some t) :
    (∀ l ∈ up.views, Same l up.store t) ∧ t.locals.length = up.store.locals.length ∧ t.retired = up.store.retired ∧
    ∀ a, t.inventory.count a = up.store.inventory.count a + (outs.flatMap (·.2.owners)).count a + v.owners.count a := by
  simp only [resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,one,two⟩ := ok
  obtain ⟨same,len,old,sum⟩ := restored one
  obtain ⟨same',len',old',sum'⟩ := resulted two
  exact ⟨fun l h => (same l h).trans (same' l h),len'.trans len,old'.trans old,fun a => by rw [sum' a,sum a]⟩

/-! The laws. -/

def total (a : Nat) (xs : List Act) : Nat := (xs.map (Act.count a)).sum

variable {p : Program} {m : State} {d : Change} {e : Full.Change}

theorem booksCount : (engine.books m).count a = total a m.acts := by
  have : ∀ xs : List Act, ((xs.flatMap fun x => x.store.retired) ++ xs.flatMap Act.ids).count a = total a xs := by
    intro xs
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.count_append,total,List.map_cons,List.sum_cons,Act.count] at ih ⊢
      omega
  exact this _

theorem totalCons {x : Act} {xs : List Act} : total a (x::xs) = x.count a + total a xs := by simp [total]

/-- One activation changes and the others stay. -/
theorem keptLive {adv : Advice} {out : Option Value} (len : t.locals.length = m.live.store.locals.length)
    (clear : ∀ i ∈ m.live.views, t.locals[i]? = m.live.store.locals[i]?)
    (sum : ∀ a, t.inventory.count a + (emitted engine out).count a = m.live.store.inventory.count a)
    (older : m.live.store.retired <:+ t.retired) :
    Kept engine m ⟨{m with live := {m.live with store := t}},adv,out⟩ := by
  refine ⟨fun a => ?_,?_⟩
  · rw [booksCount,booksCount]
    simp only [State.acts,totalCons]
    have := kept (a := a) (x := m.live) (t := t) (m := (emitted engine out).count a) (k := 0) len clear (by simpa using sum a)
    omega
  · obtain ⟨pre,eq⟩ := older
    refine ⟨pre,?_⟩
    simp only [engine,State.acts,List.flatMap_cons,← eq,List.append_assoc]

theorem emittedSame {out : Option Value} : emitted engine out = emitted Full.engine out := by cases out <;> rfl

theorem outsideViews {k : StmtKind} (ok : ((touched k).all fun l => !m.live.views.contains l) = true) :
    ∀ l ∈ m.live.views, l ∉ touched k := by
  intro l view hit
  have := List.all_eq_true.mp ok l hit
  simp_all

theorem writeKept {f : Func} (ok : write f s q o = .ok e) : Kept Full.engine s e ∧ ∃ c, e.advice = {condition := c} := by
  simp only [write,bindOk,mustOk,pureOk,reqOk] at ok
  obtain ⟨_,_,⟨x,u⟩,read,t,stored,rfl⟩ := ok
  refine ⟨keptOf (fun a => ?_) ?_,false,rfl⟩
  · have sum := (operandCount a read).1
    have change := (assignCount a stored).1
    simpa [emitted] using change.trans sum
  · exact ⟨[],((assignCount 0 stored).2.trans (operandCount 0 read).2).symm⟩

theorem insideKept {f : Func} {k : StmtKind} (ok : inside f s k = .ok e) : Kept Full.engine s e ∧ Listed e k := by
  cases k
  case Assign => exact writeKept ok

  all_goals exact performKept (f := f) ok

theorem callKept {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
    (clear : ∀ l ∈ m.live.views, l ∉ args.flatMap claimed) (ok : call p m dst i args ghosts = .ok d) :
    Kept engine m d ∧ d.advice = {} := by
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨g,_,_,_,vs,looks,back,t,given,_,_,_,_,rfl⟩ := ok
  obtain ⟨same,old,_,sum⟩ := lent given
  refine ⟨⟨fun a => ?_,?_⟩,rfl⟩
  · rw [booksCount,booksCount]
    simp only [State.acts,totalCons,emitted,List.count_nil,Nat.add_zero]
    have one := kept (a := a) (x := m.live) (t := t) (m := (seen (looks.map (·.1)) 0 vs).count a) (k := 0)
      (by
        cases h : m.live.views with
        | nil =>
          have : ∀ {s : Store} {k qs args vs looks back t}, lend p (elems p g) s k qs args = some (vs,looks,back,t) →
              t.locals.length = s.locals.length := by
            intro s k qs args vs looks back t ok
            obtain ⟨big,far⟩ := outside (args.flatMap claimed)
            exact ((lent ok).1 big far).1
          exact this given
        | cons l ls => exact (same l (clear l (by simp [h]))).1)
      (fun i h => (same i (clear i h)).2) (by simpa using sum a)
    have two : (Act.mk i ⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩
        (looks.map (·.1)) back dst).count a = (seen (looks.map (·.1)) 0 vs).count a := by
      simp [Act.count,Act.ids,seenPad]
    omega
  · simp only [engine,State.acts,List.flatMap_cons,List.nil_append,old]
    exact List.suffix_refl _

theorem answerKept {v : Value} (len : t.locals.length = m.live.store.locals.length)
    (clear : ∀ i ∈ m.live.views, t.locals[i]? = m.live.store.locals[i]?)
    (sum : ∀ a, t.inventory.count a + v.owners.count a = m.live.store.inventory.count a)
    (old : m.live.store.retired <:+ t.retired) (ok : answer p m t v = .ok d) :
    Kept engine m d ∧ d.advice = {} := by
  unfold answer at ok
  split at ok
  · cases ok
    exact ⟨keptLive (out := some v) len clear sum old,rfl⟩
  · rename_i up rest saved
    simp only [bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
    obtain ⟨g,_,outs,r,got,_,good,w,done,rfl⟩ := ok
    obtain ⟨same,len',old',sum'⟩ := collected got
    obtain ⟨same2,len2,old2,sum2⟩ := resumed done
    simp only [Bool.and_eq_true,List.isEmpty_iff] at good
    refine ⟨⟨fun a => ?_,?_⟩,rfl⟩
    · rw [booksCount,booksCount]
      simp only [State.acts,saved,totalCons,emitted,List.count_nil,Nat.add_zero]
      have one := kept (a := a) (x := m.live) (t := r) (m := (outs.flatMap (·.2.owners)).count a + v.owners.count a) (k := 0)
        (len'.trans len) (fun i h => ((same i h).2).trans (clear i h)) (by have := sum a; have := sum' a; omega)
      have two := kept (a := a) (x := up) (t := w) (m := 0) (k := (outs.flatMap (·.2.owners)).count a + v.owners.count a)
        len2 (fun i h => (same2 i h).2) (by have := sum2 a; omega)
      have empty : ({m.live with store := r} : Act).ids = [] := good.1.1
      have here : ({m.live with store := r} : Act).count a = r.retired.count a := by simp [Act.count,empty]
      have grown : ({up with store := {w with retired := r.retired ++ w.retired}} : Act).count a =
          r.retired.count a + ({up with store := w} : Act).count a := by
        simp only [Act.count,Act.ids,List.count_append]; omega
      dsimp only at here
      omega
    · obtain ⟨pre,eq⟩ := old
      refine ⟨pre,?_⟩
      simp only [engine,State.acts,saved,List.flatMap_cons,old',← eq,old2,List.append_assoc]

/-- An operation passes the identities of its arguments on. -/
theorem serveKept {op : HeapOp} {g : Func} {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
    (clear : ∀ l ∈ m.live.views, l ∉ args.flatMap claimed) (ok : serve p m op g dst i args ghosts = .ok d) :
    Kept engine m d ∧ d.advice = {} := by
  simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,vs,looks,back,t,given,_,_,ws,dead,v,ran,_,looked,e,done,rfl⟩ := ok
  obtain ⟨same,old,_,sum⟩ := lent given
  have size := operateLength ran
  obtain ⟨⟨both,more⟩,adv⟩ := answerKept (by simp [size]) (fun k view => by
      obtain ⟨⟨k',q⟩,inside,rfl⟩ := List.mem_map.mp view
      have eq := List.all_eq_true.mp looked (k',q) inside
      simp only [decide_eq_true_eq] at eq
      simp only [List.getElem?_append,size,eq]) (fun a => by
      have := operateCount ran a
      simp only [inventoryCount,Store.ids,List.flatMap_append,List.count_append,List.count_nil,labels] at this ⊢
      omega) (List.nil_suffix) done
  refine ⟨⟨fun a => ?_,?_⟩,adv⟩
  · have := both a
    rw [booksCount,booksCount] at this ⊢
    simp only [State.acts,totalCons] at this ⊢
    have one := kept (a := a) (x := m.live) (t := t) (m := (seen (looks.map (·.1)) 0 vs).count a) (k := 0)
      (by
        obtain ⟨l,far⟩ := outside (args.flatMap claimed)
        exact (same l far).1)
      (fun i h => (same i (clear i h)).2) (by simpa using sum a)
    have two : (Act.mk i ⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩
        (looks.map (·.1)) back dst).count a = (seen (looks.map (·.1)) 0 vs).count a := by
      simp [Act.count,Act.ids,seenPad]
    omega
  · simp only [engine,State.acts,List.flatMap_cons,List.nil_append,old] at more ⊢
    exact more

theorem bytePlain (b : Option UInt8) : (byteValue b).owners = [] := by
  cases b <;> simp [byteValue,Value.owners,Kind.owns]

theorem receiveKept {dst : Option Nat} (ok : receive m dst = .ok d) :
    Kept engine m d ∧ d.advice = {} := by
  simp only [receive,bindOk,mustOk,pureOk] at ok
  obtain ⟨t,put,rfl⟩ := ok
  obtain ⟨same,len,old,count⟩ := resulted put
  refine ⟨?_,rfl⟩
  change Kept engine m {data := {m with live := {m.live with store := t}, input := nextInput m.input}}
  have keep : Kept engine m {data := {m with live := {m.live with store := t}}} := by
    refine keptLive len (fun j h => (same j h).2) (fun a => ?_) ?_
    · simp [count,bytePlain,emitted]
    · rw [old]; exact List.suffix_refl _
  exact keep

theorem performed {k : StmtKind} (ok : perform p m k = .ok d) : Kept engine m d ∧ Listed d k := by
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨g,_,_,quiet,ok⟩ := ok
  have clear := outsideViews quiet
  split at ok
  · rename_i dst i args ghosts
    simp only [reach,bindOk,mustOk] at ok
    obtain ⟨g',_,ok⟩ := ok
    split at ok
    · obtain ⟨kept,adv⟩ := serveKept (fun l view hit => clear l view (by simp [touched,hit])) ok
      exact ⟨kept,false,adv⟩
    · split at ok
      · unfold emit at ok
        split at ok <;> try contradiction
        cases ok
        exact ⟨⟨fun _ => rfl,List.suffix_refl _⟩,false,rfl⟩
      · split at ok
        · obtain ⟨kept,adv⟩ := receiveKept ok
          exact ⟨kept,false,adv⟩
        obtain ⟨kept,adv⟩ := callKept (fun l view hit => clear l view (by simp [touched,hit])) ok
        exact ⟨kept,false,adv⟩
  · rename_i arg
    cases arg with
    | none =>
      obtain ⟨kept,adv⟩ := answerKept rfl (fun _ _ => rfl) (fun a => by simp [Value.owners,Kind.owns]) (List.suffix_refl _) ok
      exact ⟨kept,false,adv⟩
    | some o =>
      simp only [bindOk,mustOk,Prod.exists] at ok
      obtain ⟨v,t,read,ok⟩ := ok
      obtain ⟨l,far⟩ := outside (moved o)
      obtain ⟨kept,adv⟩ := answerKept (operandSame far read).1 (fun i h => (operandSame (clear i h) read).2)
        (fun a => (operandCount a read).1) (by rw [(operandCount 0 read).2]; exact List.suffix_refl _) ok
      exact ⟨kept,false,adv⟩
  · simp only [bindOk,pureOk] at ok
    obtain ⟨e,done,rfl⟩ := ok
    obtain ⟨kept,listed⟩ := insideKept done
    have len : e.data.locals.length = m.live.store.locals.length := by
      obtain ⟨l,far⟩ := outside (touched k)
      exact (insideSame far done).1
    refine ⟨keptLive len (fun i h => (insideSame (clear i h) done).2) (fun a => ?_) kept.2,listed⟩
    rw [emittedSame]
    exact kept.1 a

theorem branchSame {l : Nat} (far : l ∉ moved o) (ok : Full.branch s o = .ok e) : Same l s e.data := by
  simp only [Full.branch,bindOk,mustOk] at ok
  obtain ⟨_,read,eval⟩ := ok
  split at eval <;> try contradiction
  cases eval
  exact operandSame far read

/-- The calling interpreter meets every ownership premise of the driver. -/
theorem lawful : Lawful engine where
  keeps _ _ _ _ _ ok := (performed ok).1
  tests s c d ok := by
    simp only [engine,branch,bindOk,reqOk,pureOk] at ok
    obtain ⟨_,quiet,e,done,rfl⟩ := ok
    obtain ⟨kept,x,adv⟩ := branchKept done
    have clear : ∀ l ∈ s.live.views, l ∉ moved c := fun l view hit => by
      have := List.all_eq_true.mp quiet l hit
      simp_all
    have fixed : ∀ l, l ∉ moved c → Same l s.live.store e.data := fun l far => branchSame far done
    obtain ⟨l,far⟩ := outside (moved c)
    refine ⟨keptLive (fixed l far).1 (fun i h => (fixed i (clear i h)).2) (fun a => ?_) kept.2,x,adv⟩
    rw [emittedSame]
    exact kept.1 a
  lists _ _ _ _ _ ok := (performed ok).2

#print axioms insideSame
#print axioms lent
#print axioms collected
#print axioms resumed
#print axioms callKept
#print axioms answerKept
#print axioms serveKept
#print axioms lawful
end Makoto.S1.Raw.Full.Calls
