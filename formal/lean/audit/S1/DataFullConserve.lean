import DataFullOps

/-! Each primitive conserves the count of every box identity across retired
    names, live slots and the returned value. Nothing here inspects the
    result with an ownership checker. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

variable {i a : Nat} {v w x y root next : Value} {xs : List Value} {s t u : Store}
variable {q : Place} {o : Operand} {d : Change}

theorem inventoryCount (a : Nat) (s : Store) :
    s.inventory.count a = s.retired.count a + s.ids.count a := by
  simp [Store.inventory]

theorem setCount (a : Nat) (h : xs[i]? = some v) :
    ((xs.set i w).flatMap Value.owners).count a + v.owners.count a =
      (xs.flatMap Value.owners).count a + w.owners.count a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases h
      simp only [List.set_cons_zero,List.flatMap_cons,List.count_append]
      omega
    | succ i =>
      have step := ih (i := i) h
      simp only [List.set_cons_succ,List.flatMap_cons,List.count_append]
      omega

theorem patchCount {path : List Nat} (a : Nat)
    (seen : get path root = some v) (ok : patch path root w = some next) :
    next.owners.count a + v.owners.count a = root.owners.count a + w.owners.count a := by
  induction path generalizing root next with
  | nil => cases seen; cases ok; exact Nat.add_comm _ _
  | cons i is ih =>
    cases root with
    | node k children =>
      simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨child,found,atChild⟩ := seen
      obtain ⟨y,other,z,changed,rfl⟩ := ok
      rw [found] at other
      cases other
      have recursed := ih atChild changed
      have written := setCount (w := z) a found
      simp only [Value.owners,List.count_append]
      omega

theorem noHole : empty.owners = [] := by simp [Value.owners,Kind.owns]

theorem replaceCount {j : Nat} (a : Nat) (slot : s.locals[j]? = some root)
    (ok : s.replace j next = some t) :
    t.ids.count a + root.owners.count a = s.ids.count a + next.owners.count a ∧
      t.retired = s.retired := by
  simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  exact ⟨setCount a slot,rfl⟩

theorem assignCount (a : Nat) (ok : assign s q v = some t) :
    t.inventory.count a = s.inventory.count a + v.owners.count a ∧ t.retired = s.retired := by
  simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨owner,path,old⟩,found,_,both,z,changed,stored⟩ := ok
  obtain ⟨rootAt,oldAt⟩ := atPlace found
  have clean : v.live = true ∧ old.owners = [] := by simpa [guard] using both
  have nested := patchCount a oldAt changed
  obtain ⟨whole,same⟩ := replaceCount a rootAt stored
  rw [clean.2,List.count_nil] at nested
  refine ⟨?_,same⟩
  rw [inventoryCount,inventoryCount,same]
  omega

/-- The elements before, inside and after a row. -/
theorem threeWay {w : Row} (le : w.lo ≤ w.hi) :
    w.elems.take w.lo ++ (w.elems.take w.hi).drop w.lo ++ w.elems.drop w.hi = w.elems := by
  have : w.elems.take w.lo = (w.elems.take w.hi).take w.lo := by rw [List.take_take,Nat.min_eq_left le]
  rw [this,List.take_append_drop,List.take_append_drop]

theorem fillCount {w : Row} {ys : List Value} (a : Nat) (ok : rowAt s q = some w) (changed : w.fill ys = some next)
    (stored : s.replace q.localId next = some t) :
    t.inventory.count a + w.value.owners.count a = s.inventory.count a + (ys.flatMap Value.owners).count a ∧
      t.retired = s.retired := by
  obtain ⟨slot,seen,_,le,_⟩ := rowed ok
  have nested := patchCount a seen changed
  obtain ⟨whole,same⟩ := replaceCount a slot stored
  have parts : (w.elems.flatMap Value.owners).count a = ((w.elems.take w.lo).flatMap Value.owners).count a +
      (((w.elems.take w.hi).drop w.lo).flatMap Value.owners).count a + ((w.elems.drop w.hi).flatMap Value.owners).count a := by
    conv => lhs; rw [← threeWay le]
    simp only [List.flatMap_append,List.count_append]
  refine ⟨?_,same⟩
  simp only [Row.value,Value.owners,Kind.owns,List.nil_append,List.flatMap_append,List.count_append] at nested ⊢
  rw [inventoryCount,inventoryCount,same]
  omega

theorem holesFree {n : Nat} : (List.replicate n empty).flatMap Value.owners = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun x inside => ?_
  rw [List.eq_of_mem_replicate inside]; exact noHole

variable {slice : Bool}

/-- Taking and giving change one slot and nothing else. -/
theorem takeStored (ok : take s q slice = some (v,t)) : ∃ x, s.replace q.localId x = some t := by
  unfold take at ok
  split at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  · obtain ⟨_,_,_,_,_,_,_,stored,_,rfl⟩ := ok; exact ⟨_,stored⟩
  · obtain ⟨_,_,_,_,_,_,_,stored,_,rfl⟩ := ok; exact ⟨_,stored⟩

theorem giveStored (ok : give s q v = some t) : ∃ x, s.replace q.localId x = some t := by
  unfold give at ok
  split at ok
  · simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,stored⟩ := ok; exact ⟨_,stored⟩
  · split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,stored⟩ := ok; exact ⟨_,stored⟩

theorem takeCount (a : Nat) (ok : take s q slice = some (v,t)) :
    t.inventory.count a + v.owners.count a = s.inventory.count a ∧ t.retired = s.retired := by
  unfold take at ok
  split at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  · obtain ⟨w,found,_,_,z,changed,_,stored,rfl,rfl⟩ := ok
    have := fillCount a found changed stored
    simpa [holesFree] using this
  · obtain ⟨⟨owner,path,x⟩,found,_,_,z,changed,_,stored,rfl,rfl⟩ := ok
    obtain ⟨rootAt,oldAt⟩ := atPlace found
    have nested := patchCount a oldAt changed
    obtain ⟨whole,same⟩ := replaceCount a rootAt stored
    rw [noHole,List.count_nil] at nested
    refine ⟨?_,same⟩
    rw [inventoryCount,inventoryCount,same]
    dsimp only at nested ⊢
    omega

theorem giveCount (a : Nat) (ok : give s q v = some t) :
    t.inventory.count a = s.inventory.count a + v.owners.count a ∧ t.retired = s.retired := by
  unfold give at ok
  split at ok
  · exact assignCount a ok
  · rename_i w found
    split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,allowed,List.isEmpty_iff] at ok
    obtain ⟨_,⟨_,_,none⟩,_,changed,stored⟩ := ok
    have := fillCount a found changed stored
    rw [none] at this
    simpa [Value.owners,Kind.owns] using this

theorem dropCount (a : Nat) (ok : dropAt s q = some t) :
    t.inventory.count a = s.inventory.count a ∧ s.retired <:+ t.retired := by
  simp only [dropTakes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨v,u⟩,taken,rfl⟩ := ok
  obtain ⟨sum,same⟩ := takeCount a taken
  refine ⟨?_,⟨v.owners,by simp [same]⟩⟩
  rw [inventoryCount] at sum ⊢
  change (v.owners ++ u.retired).count a + u.ids.count a = _
  rw [List.count_append]
  omega

theorem constantFree {k : ConstVal} (ok : constant k = some v) : v.owners = [] := by
  cases k <;> try contradiction
  all_goals
    simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    first | obtain ⟨_,_,_,_,rfl⟩ := ok | subst v
    simp [number,unit,bit,Value.owners,Kind.owns]

theorem rootLoad (ok : load s ⟨i,[]⟩ = some v) : s.locals[i]? = some v := by
  obtain ⟨root,path,found,_⟩ := loadAt ok
  obtain ⟨slot,seen⟩ := atPlace found
  simp only [locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at found
  obtain ⟨_,_,_,rfl,_,_,_,rfl,_⟩ := found
  cases seen
  exact slot

theorem operandCount {o : Operand} (a : Nat) (ok : readOperand s o = some (v,t)) :
    t.inventory.count a + v.owners.count a = s.inventory.count a ∧ t.retired = s.retired := by
  cases o <;> simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  case Move =>
    obtain ⟨x,read,u,stored,rfl,rfl⟩ := ok
    obtain ⟨whole,same⟩ := replaceCount a (rootLoad read) stored
    rw [noHole,List.count_nil] at whole
    refine ⟨?_,same⟩
    rw [inventoryCount,inventoryCount,same]
    omega
  case Copy =>
    obtain ⟨x,_,_,clean,rfl,rfl⟩ := ok
    have clear : x.owners = [] := by simpa [guard] using clean
    simp [clear]
  case Const =>
    obtain ⟨x,found,rfl,rfl⟩ := ok
    simp [constantFree found]

theorem operandsCount {os : List Operand} (a : Nat) (ok : readAll s os = some (xs,t)) :
    t.inventory.count a + (xs.flatMap Value.owners).count a = s.inventory.count a ∧
    t.retired = s.retired := by
  induction os generalizing s xs with
  | nil => cases ok; simp
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨v,u⟩,first,⟨vs,r⟩,rest,rfl,rfl⟩ := ok
    obtain ⟨one,oneEq⟩ := operandCount a first
    obtain ⟨many,manyEq⟩ := ih rest
    dsimp only at one many
    refine ⟨?_,manyEq.trans oneEq⟩
    simp only [List.flatMap_cons,List.count_append]
    omega

theorem numberFree {n : Int} {ty : IntTy} : (number n ty).owners = [] := by
  simp [number,Value.owners,Kind.owns]

theorem bitFree {b : Bool} : (bit b).owners = [] := by simp [bit,Value.owners,Kind.owns]

theorem leafFree {n : Int} {ty : IntTy} : (Value.node (.number n ty) []).owners = [] := numberFree

theorem binaryFree {op : BinOp} (ok : binary op x y = .ok v) :
    x.owners = [] ∧ y.owners = [] ∧ v.owners = [] := by
  unfold binary at ok
  split at ok
  · simp only [bindOk,reqOk,pureOk,Bool.and_eq_true,List.isEmpty_iff] at ok
    obtain ⟨_,both,rfl⟩ := ok
    exact ⟨both.1.2,both.2,bitFree⟩
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp only [bindOk] at ok
    obtain ⟨_,_,ok⟩ := ok
    refine ⟨numberFree,numberFree,?_⟩
    split at ok
    · cases ok; exact bitFree
    · simp only [bindOk,pureOk] at ok
      obtain ⟨_,_,rfl⟩ := ok
      exact numberFree

theorem unaryFree {op : UnOp} (ok : unary op x = .ok v) : x.owners = [] ∧ v.owners = [] := by
  unfold unary at ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    cases ok
    exact ⟨bitFree,bitFree⟩
  · split at ok <;> try contradiction
    · split at ok <;> try contradiction
      simp only [bindOk,pureOk] at ok
      obtain ⟨_,_,rfl⟩ := ok
      exact ⟨numberFree,numberFree⟩
    · cases ok; exact ⟨numberFree,numberFree⟩

theorem repeated (n : Nat) (free : x.owners = []) :
    (List.replicate n x).flatMap Value.owners = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,free]

def Moves (a : Nat) (s t : Store) (v : Value) : Prop :=
  t.inventory.count a + v.owners.count a = s.inventory.count a ∧ s.retired <:+ t.retired

theorem computed {r : Rvalue} (a : Nat) (ok : compute s r = .ok (v,t)) : Moves a s t v := by
  cases r <;>
    simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at ok
  case Use | Coerce =>
    obtain ⟨sum,e⟩ := operandCount a ok
    exact ⟨sum,⟨[],e.symm⟩⟩
  case Unary =>
    obtain ⟨⟨x,u⟩,read,z,eval,rfl,rfl⟩ := ok
    obtain ⟨xh,zh⟩ := unaryFree eval
    obtain ⟨sum,e⟩ := operandCount a read
    rw [xh] at sum
    exact ⟨by simpa [zh] using sum,⟨[],e.symm⟩⟩
  case Binary =>
    obtain ⟨⟨x,u⟩,left,⟨y,t'⟩,right,z,eval,rfl,rfl⟩ := ok
    obtain ⟨xh,yh,zh⟩ := binaryFree eval
    obtain ⟨one,e⟩ := operandCount a left
    obtain ⟨two,h⟩ := operandCount a right
    rw [xh] at one
    rw [yh] at two
    simp only [List.count_nil,Nat.add_zero] at one two
    exact ⟨by simpa [zh] using two.trans one,⟨[],(h.trans e).symm⟩⟩
  case Cast =>
    obtain ⟨⟨x,u⟩,read,eval⟩ := ok
    split at eval <;> try contradiction
    rename_i same
    cases same
    simp only [bindOk,pureOk,Prod.mk.injEq] at eval
    obtain ⟨_,_,rfl,rfl⟩ := eval
    obtain ⟨sum,e⟩ := operandCount a read
    rw [leafFree] at sum
    exact ⟨by simpa [numberFree] using sum,⟨[],e.symm⟩⟩
  case Load =>
    obtain ⟨x,_,_,clean,rfl,rfl⟩ := ok
    have no : x.owners = [] := by simpa using clean
    simp [Moves,no]
  case Len =>
    obtain ⟨_,_,rfl,rfl⟩ := ok
    simp [Moves,numberFree]
  case Tag =>
    obtain ⟨_,_,k,_,rfl,rfl⟩ := ok
    simp [Moves,numberFree]
  case Repeat =>
    obtain ⟨⟨x,u⟩,read,_,legal,rfl,rfl⟩ := ok
    obtain ⟨sum,e⟩ := operandCount a read
    refine ⟨?_,⟨[],e.symm⟩⟩
    simp only [Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq] at legal
    rcases legal with free | rfl
    · rw [free] at sum
      simpa [Value.owners,Kind.owns,repeated _ free] using sum
    · simpa [Value.owners,Kind.owns] using sum
  case Some =>
    obtain ⟨⟨x,u⟩,read,rfl,rfl⟩ := ok
    obtain ⟨sum,e⟩ := operandCount a read
    exact ⟨by simpa [Value.owners,Kind.owns] using sum,⟨[],e.symm⟩⟩
  case None =>
    cases ok
    simp [Moves,Value.owners,Kind.owns]
  case Unbox op =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨pair,seen,eval⟩ := ok
    split at eval <;> try contradiction
    rename_i ticket value rem
    cases eval
    obtain ⟨sum,e⟩ := operandCount a seen
    refine ⟨?_,⟨[ticket],by simp [e]⟩⟩
    simp [Store.inventory,Store.ids,Value.owners,Kind.owns,List.count_append,
      List.count_cons] at sum ⊢
    omega
  case Unpack op =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨pair,seen,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    obtain ⟨sum,e⟩ := operandCount a seen
    exact ⟨by simpa [Value.owners,Kind.owns] using sum,⟨[],e.symm⟩⟩
  all_goals
    obtain ⟨⟨xs,u⟩,seen,rfl,rfl⟩ := ok
    obtain ⟨sum,e⟩ := operandsCount a seen
    exact ⟨by simpa [Value.owners,Kind.owns] using sum,⟨[],e.symm⟩⟩

def held (xs : List Part) : List Nat := xs.flatMap (·.2.owners)

theorem zipped {binds : List (Option Nat)} (same : xs.length = binds.length) :
    held (binds.zip xs) = xs.flatMap Value.owners := by
  induction xs generalizing binds with
  | nil => simp [held]
  | cons x xs ih =>
    cases binds with
    | nil => simp at same
    | cons b binds =>
      have := ih (binds := binds) (by simpa using same)
      simp only [held] at this
      simp [held,this]

/-- An accepted value is split into parts with the same identities. -/
theorem partsHeld {pat : Pattern} {ps : List Part} (yes : accepts pat v = true)
    (ok : parts pat v = some ps) : held ps = v.owners := by
  unfold parts at ok
  split at ok
  · rename_i b k x
    cases ok
    cases k <;> simp_all [accepts,held,Value.owners,Kind.owns]
  · rename_i n binds k ys
    split at ok <;> try contradiction
    rename_i same
    cases ok
    rw [zipped same]
    cases k <;> simp_all [accepts,tagOf,Value.owners,Kind.owns]
  · cases ok; simp [held]

/-- The selected arm is a written arm which accepts the value. No earlier
    arm accepts it. -/
theorem picked {ps : List Pattern} {n k : Nat} {out : List Part}
    (ok : pick ps v n = some (k,out)) :
    ∃ j pat, k = n + j ∧ ps[j]? = some pat ∧ accepts pat v = true ∧
      parts pat v = some out ∧ ∀ e, e < j → ∃ r, ps[e]? = some r ∧ accepts r v = false := by
  induction ps generalizing n with
  | nil => contradiction
  | cons r rs ih =>
    rw [pick] at ok
    split at ok <;> rename_i yes
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at ok
      obtain ⟨_,split,rfl,rfl⟩ := ok
      exact ⟨0,r,rfl,rfl,yes,split,by simp⟩
    · obtain ⟨j,pat,rfl,found,good,split,before⟩ := ih ok
      refine ⟨j+1,pat,by omega,found,good,split,?_⟩
      intro e lt
      cases e with
      | zero => exact ⟨r,rfl,by simpa using yes⟩
      | succ e => exact before e (by omega)

theorem boundCount {ps : List Part} (a : Nat) (ok : bindAll s ps = some t) :
    t.inventory.count a + (lost ps).count a = s.inventory.count a + (held ps).count a ∧
      t.retired = s.retired := by
  induction ps generalizing s with
  | nil => cases ok; simp [lost,held]
  | cons part ps ih =>
    obtain ⟨b,x⟩ := part
    cases b with
    | none =>
      obtain ⟨sum,same⟩ := ih ok
      refine ⟨?_,same⟩
      simp only [lost,held,List.flatMap_cons,List.count_append,Option.isNone_none,if_true] at sum ⊢
      omega
    | some l =>
      simp only [bindAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨u,first,rest⟩ := ok
      obtain ⟨one,oneSame⟩ := assignCount a first
      obtain ⟨sum,same⟩ := ih rest
      refine ⟨?_,same.trans oneSame⟩
      simp only [lost,held,List.flatMap_cons,List.count_append,Option.isNone_some,
        Bool.false_eq_true,if_false,List.count_nil] at sum ⊢
      omega

theorem engineBooks (s : Store) : engine.books s = s.inventory := rfl

theorem keptOf (sum : ∀ a, d.data.inventory.count a + (emitted engine d.result).count a =
    s.inventory.count a) (older : s.retired <:+ d.data.retired) : Kept engine s d := ⟨sum,older⟩

theorem branchKept {c : Operand} (ok : branch s c = .ok d) :
    Kept engine s d ∧ ∃ x, d.advice = {condition := x} := by
  simp only [branch,bindOk,mustOk] at ok
  obtain ⟨pair,read,eval⟩ := ok
  split at eval <;> try contradiction
  cases eval
  refine ⟨keptOf ?_ ⟨[],(operandCount 0 read).2.symm⟩,_,rfl⟩
  intro a
  simpa [emitted,Value.owners,Kind.owns] using (operandCount a read).1

theorem selectKept {c : Operand} {ps : List Pattern} (ok : select s c ps = .ok d) :
    Kept engine s d ∧ ∃ i, i < ps.length ∧ d.advice = {arm := i} := by
  simp only [select,bindOk,mustOk,pureOk] at ok
  obtain ⟨⟨v,t⟩,read,⟨i,xs⟩,chosen,u,bound,rfl⟩ := ok
  obtain ⟨j,pat,at0,found,yes,split,_⟩ := picked chosen
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  refine ⟨keptOf ?_ ?_,i,by omega,rfl⟩
  · intro a
    have one := (operandCount a read).1
    have two := (boundCount a bound).1
    rw [partsHeld yes split] at two
    simp only [inventoryCount,emitted,List.count_nil,Nat.add_zero,Store.ids,
      List.count_append] at one two ⊢
    omega
  · rw [(boundCount 0 bound).2]
    exact ⟨lost xs,by simp [(operandCount 0 read).2]⟩

theorem performKept {f : Func} {k : StmtKind} (ok : perform f s k = .ok d) :
    Kept engine s d ∧ Listed d k := by
  cases k <;> try contradiction
  case If => exact branchKept ok
  case Switch =>
    have := selectKept ok
    simpa only [Listed,List.length_map] using this
  all_goals
    first
    | cases ok; exact ⟨keptOf (by simp [emitted]) (List.suffix_refl _),false,rfl⟩
    | simp only [perform,bindOk,mustOk,pureOk,reqOk] at ok
  case Let =>
    obtain ⟨⟨x,u⟩,calcOk,t,assigned,rfl⟩ := ok
    refine ⟨keptOf (fun a => ?_) ?_,false,rfl⟩
    · obtain ⟨sum,_⟩ := computed a calcOk
      obtain ⟨change,_⟩ := assignCount a assigned
      simpa [emitted] using change.trans sum
    · rw [(assignCount 0 assigned).2]; exact (computed 0 calcOk).2
  case Assign =>
    obtain ⟨_,_,_,_,⟨x,u⟩,read,t,assigned,rfl⟩ := ok
    refine ⟨keptOf (fun a => ?_) ?_,false,rfl⟩
    · obtain ⟨sum,_⟩ := operandCount a read
      obtain ⟨change,_⟩ := assignCount a assigned
      simpa [emitted] using change.trans sum
    · exact ⟨[],((assignCount 0 assigned).2.trans (operandCount 0 read).2).symm⟩
  case Drop =>
    obtain ⟨t,dropped,rfl⟩ := ok
    exact ⟨keptOf (fun a => by simpa [emitted] using (dropCount a dropped).1)
      (dropCount 0 dropped).2,false,rfl⟩
  case VariantCheck =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
    exact ⟨keptOf (by simp [emitted]) (List.suffix_refl _),false,rfl⟩
  case Return arg =>
    cases arg with
    | none =>
      cases ok
      exact ⟨keptOf (by simp [emitted,engine,Value.owners,Kind.owns]) (List.suffix_refl _),false,rfl⟩
    | some =>
      simp only [bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨v,t⟩,read,rfl⟩ := ok
      exact ⟨keptOf (fun a => (operandCount a read).1) ⟨[],(operandCount 0 read).2.symm⟩,false,rfl⟩
  case BoundsCheck =>
    obtain ⟨_,_,_,read,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,assigned,rfl⟩ := done
    refine ⟨keptOf (fun a => ?_) ?_,false,rfl⟩
    · obtain ⟨sum,_⟩ := operandCount a read
      obtain ⟨change,_⟩ := assignCount a assigned
      rw [leafFree] at sum
      rw [numberFree] at change
      change u.inventory.count a + [].count a = s.inventory.count a
      simpa using change.trans sum
    · exact ⟨[],((assignCount 0 assigned).2.trans (operandCount 0 read).2).symm⟩
  case RangeCheck =>
    simp only [measure,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,first,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk] at done
    obtain ⟨_,second,done⟩ := done
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,one,r,two,rfl⟩ := done
    refine ⟨keptOf (fun a => ?_) ?_,false,rfl⟩
    · have a1 := (operandCount a first).1
      have a2 := (operandCount a second).1
      have b1 := (assignCount a one).1
      have b2 := (assignCount a two).1
      rw [leafFree] at a1 a2
      rw [numberFree] at b1 b2
      change r.inventory.count a + [].count a = s.inventory.count a
      simp only [List.count_nil] at *
      omega
    · exact ⟨[],((assignCount 0 two).2.trans ((assignCount 0 one).2.trans
        ((operandCount 0 second).2.trans (operandCount 0 first).2))).symm⟩

/-- The interpreter meets every ownership premise of the driver. -/
theorem lawful : Lawful engine where
  keeps _ _ _ _ _ ok := (performKept ok).1
  tests _ _ _ ok := branchKept ok
  lists _ _ _ _ _ ok := (performKept ok).2

#print axioms computed
#print axioms partsHeld
#print axioms picked
#print axioms boundCount
#print axioms selectKept
#print axioms performKept
#print axioms lawful
end Makoto.S1.Raw.Full
