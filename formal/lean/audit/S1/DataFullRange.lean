import DataFullFaults

/-! Successful operations keep every integer in its type, and payload
    binding places each part in its own slot. These facts do not use the
    type check that the driver applies after an effect. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

variable {s t u : Store} {v x y : Value} {ty : IntTy} {n : Int} {d : Change}

theorem numberSound : (number n ty).sound = true ↔ Fits (Data.signed ty) (Data.bits ty) n := by
  simp [number,Value.every,small,rangeEq]

theorem bitSound {b : Bool} : (bit b).sound = true := by simp [bit,Value.every,small]

theorem unitSound : unit.sound = true := by simp [Value.every,small]

theorem constantSound {k : ConstVal} (ok : constant k = some v) : v.sound = true := by
  cases k <;> try contradiction
  all_goals
    simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
  case Int =>
    obtain ⟨_,_,_,inside,rfl⟩ := ok
    exact numberSound.mpr ((rangeEq ..).mp (by simpa [guard] using inside))
  case Bool => cases ok; exact bitSound
  case Unit => cases ok; exact unitSound

theorem operandSound {o : Operand} (all : s.every small = true)
    (ok : readOperand s o = some (v,t)) : v.sound = true ∧ t.every small = true := by
  cases o <;> simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  case Move =>
    obtain ⟨x,read,u,stored,rfl,rfl⟩ := ok
    exact ⟨loadEvery all read,replaceEvery all (by simp [Value.every,small]) stored⟩
  case Copy => obtain ⟨x,read,_,_,rfl,rfl⟩ := ok; exact ⟨loadEvery all read,all⟩
  case Const => obtain ⟨x,found,rfl,rfl⟩ := ok; exact ⟨constantSound found,all⟩

theorem operandsSound {os : List Operand} {xs : List Value} (all : s.every small = true)
    (ok : readAll s os = some (xs,t)) :
    (∀ x ∈ xs, x.sound = true) ∧ t.every small = true ∧ xs.length = os.length := by
  induction os generalizing s xs with
  | nil => cases ok; exact ⟨by simp,all,rfl⟩
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨v,u⟩,first,⟨vs,r⟩,rest,rfl,rfl⟩ := ok
    obtain ⟨good,next⟩ := operandSound all first
    obtain ⟨many,last,len⟩ := ih next rest
    refine ⟨?_,last,by simp [len]⟩
    intro x inside
    rcases List.mem_cons.mp inside with rfl | later
    · exact good
    · exact many x later

theorem binarySound {op : BinOp} (xs : x.sound = true) (ys : y.sound = true)
    (ok : binary op x y = .ok v) : v.sound = true := by
  unfold binary at ok
  split at ok
  · simp only [bindOk,pureOk] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact bitSound
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i i t _ j u
    simp only [bindOk,reqOk,decide_eq_true_eq] at ok
    obtain ⟨_,types,ok⟩ := ok
    split at ok
    · cases ok; exact bitSound
    · simp only [bindOk,pureOk] at ok
      obtain ⟨r,calc',rfl⟩ := ok
      refine numberSound.mpr (arithFits (numberSound.mp xs) ?_ calc')
      intro plain
      rw [plain] at types
      cases types
      exact numberSound.mp ys

theorem unarySound {op : UnOp} (ok : unary op x = .ok v) : v.sound = true := by
  unfold unary at ok
  split at ok <;> try contradiction
  · split at ok <;> cases ok
    exact bitSound
  · split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i sg
      simp only [bindOk,pureOk,exactOk] at ok
      obtain ⟨_,⟨fit,rfl⟩,rfl⟩ := ok
      exact numberSound.mpr (by rw [sg]; exact fit)
    · cases ok; exact numberSound.mpr complementFits

theorem rowSmall {k : Kind} {n : Nat} (row : k.row = true) (ok : small k n = true) : n < 2^64 := by
  cases k <;> simp_all [Kind.row,small]
  omega

/-- Lengths and variant indices that the wire format can express. -/
def sized : Rvalue → Bool
  | .Array xs => decide (xs.length < 2^64)
  | .Repeat _ n => decide (n < 2^64)
  | .Variant _ k _ => decide (k < 2^32)
  | _ => true

theorem nodeSound {k : Kind} {xs : List Value} : (Value.node k xs).sound = true ↔
    small k xs.length = true ∧ ∀ x ∈ xs, x.sound = true := by
  simp [Value.every]

theorem computeSound {rv : Rvalue} (all : s.every small = true) (legal : sized rv = true)
    (ok : compute s rv = .ok (v,t)) : v.sound = true ∧ t.every small = true := by
  cases rv <;>
    simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at ok
  case Use | Coerce => exact operandSound all ok
  case Unary =>
    obtain ⟨⟨x,u⟩,read,z,eval,rfl,rfl⟩ := ok
    exact ⟨unarySound eval,(operandSound all read).2⟩
  case Binary =>
    obtain ⟨⟨x,u⟩,left,⟨y,t'⟩,right,z,eval,rfl,rfl⟩ := ok
    obtain ⟨xs,next⟩ := operandSound all left
    obtain ⟨ys,last⟩ := operandSound next right
    exact ⟨binarySound xs ys eval,last⟩
  case Cast =>
    obtain ⟨⟨x,u⟩,read,eval⟩ := ok
    split at eval <;> try contradiction
    rename_i same
    cases same
    simp only [bindOk,pureOk,Prod.mk.injEq] at eval
    obtain ⟨_,made,rfl,rfl⟩ := eval
    exact ⟨numberSound.mpr (convertFits made),(operandSound all read).2⟩
  case Load =>
    obtain ⟨x,read,_,clean,rfl,rfl⟩ := ok
    exact ⟨loadEvery all read,all⟩
  case Len =>
    obtain ⟨w,found,rfl,rfl⟩ := ok
    obtain ⟨_,_,row,_,inside⟩ := rowed found
    have len := rowSmall row (rowEvery all found).1
    refine ⟨numberSound.mpr ?_,all⟩
    simp only [Data.signed,Data.bits,Fits,Bool.false_eq_true,if_false]
    omega
  case Tag =>
    obtain ⟨⟨root,path,x⟩,found,k,tag,rfl,rfl⟩ := ok
    obtain ⟨slot,seen⟩ := atPlace found
    have good := getEvery (List.all_eq_true.mp all root (List.mem_of_getElem? slot)) seen
    refine ⟨numberSound.mpr ?_,all⟩
    simp only [Data.signed,Data.bits,Fits,Bool.false_eq_true,if_false]
    obtain ⟨tag',xs⟩ := x
    unfold tagOf at tag
    split at tag <;> cases tag
    · rename_i same
      cases same
      have low := (nodeSound.mp good).1
      simp only [small,decide_eq_true_eq] at low
      omega
    · decide
    · decide
  case Repeat elem len =>
    obtain ⟨⟨x,u⟩,read,_,_,rfl,rfl⟩ := ok
    obtain ⟨good,next⟩ := operandSound all read
    refine ⟨nodeSound.mpr ⟨by simpa [small,sized] using legal,?_⟩,next⟩
    intro y inside
    rw [List.eq_of_mem_replicate inside]
    exact good
  case Some =>
    obtain ⟨⟨x,u⟩,read,rfl,rfl⟩ := ok
    obtain ⟨good,next⟩ := operandSound all read
    exact ⟨nodeSound.mpr ⟨rfl,by simpa using good⟩,next⟩
  case None =>
    cases ok
    exact ⟨nodeSound.mpr ⟨rfl,by simp⟩,all⟩
  case Unbox | Unpack =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨pair,seen,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    obtain ⟨good,next⟩ := operandSound all seen
    exact ⟨(nodeSound.mp good).2 _ (by simp),next⟩
  all_goals
    obtain ⟨⟨xs,u⟩,seen,rfl,rfl⟩ := ok
    obtain ⟨good,next,len⟩ := operandsSound all seen
    refine ⟨nodeSound.mpr ⟨?_,good⟩,next⟩
    first | rfl | simpa [small,sized,len] using legal

theorem partsSound {pat : Pattern} {ps : List Part} (good : v.sound = true)
    (ok : parts pat v = some ps) : ∀ q ∈ ps, q.2.sound = true := by
  unfold parts at ok
  split at ok
  · cases ok
    simpa using (nodeSound.mp good).2
  · split at ok <;> try contradiction
    cases ok
    intro q inside
    exact (nodeSound.mp good).2 q.2 (List.of_mem_zip inside).2
  · cases ok; simpa using good

theorem bindSound {ps : List Part} (all : s.every small = true)
    (good : ∀ q ∈ ps, q.2.sound = true) (ok : bindAll s ps = some t) :
    t.every small = true := by
  induction ps generalizing s with
  | nil => cases ok; exact all
  | cons q ps ih =>
    obtain ⟨b,x⟩ := q
    cases b with
    | none => exact ih all (fun q h => good q (by simp [h])) ok
    | some l =>
      simp only [bindAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨u,first,rest⟩ := ok
      exact ih (assignEvery all (good (some l,x) (by simp)) first) (fun q h => good q (by simp [h])) rest

def expressible : StmtKind → Bool
  | .Let _ rv => sized rv
  | _ => true

/-- Every statement keeps the store and its result representable. -/
theorem performSound {f : Func} {k : StmtKind} (all : s.every small = true)
    (legal : expressible k = true) (ok : perform f s k = .ok d) :
    d.data.every small = true ∧ ∀ v, d.result = some v → v.sound = true := by
  cases k <;> try contradiction
  case If =>
    simp only [perform,branch,bindOk,mustOk] at ok
    obtain ⟨pair,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    exact ⟨(operandSound all read).2,by simp⟩
  case Switch =>
    simp only [perform,select,bindOk,mustOk,pureOk] at ok
    obtain ⟨⟨v,t⟩,read,⟨i,xs⟩,chosen,u,bound,rfl⟩ := ok
    obtain ⟨good,next⟩ := operandSound all read
    obtain ⟨_,_,_,_,_,split,_⟩ := picked chosen
    exact ⟨bindSound (s := {t with retired := lost xs ++ t.retired}) next
      (partsSound good split) bound,by simp⟩
  all_goals
    first
    | cases ok; exact ⟨all,by simp⟩
    | simp only [perform,bindOk,mustOk,pureOk,reqOk] at ok
  case Let =>
    obtain ⟨⟨x,u⟩,calcOk,t,assigned,rfl⟩ := ok
    obtain ⟨good,next⟩ := computeSound all legal calcOk
    exact ⟨assignEvery next good assigned,by simp⟩
  case Assign =>
    obtain ⟨_,_,_,_,⟨x,u⟩,read,t,assigned,rfl⟩ := ok
    obtain ⟨good,next⟩ := operandSound all read
    exact ⟨assignEvery next good assigned,by simp⟩
  case Drop =>
    obtain ⟨t,dropped,rfl⟩ := ok
    exact ⟨dropEvery all rfl dropped,by simp⟩
  case VariantCheck =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
    exact ⟨all,by simp⟩
  case Return arg =>
    cases arg with
    | none => cases ok; exact ⟨all,by simpa using unitSound⟩
    | some =>
      simp only [bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨v,t⟩,read,rfl⟩ := ok
      obtain ⟨good,next⟩ := operandSound all read
      exact ⟨next,by simpa using good⟩
  case BoundsCheck =>
    obtain ⟨_,_,_,read,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,assigned,rfl⟩ := done
    obtain ⟨good,next⟩ := operandSound all read
    have last : u.every small = true := assignEvery next good assigned
    exact ⟨last,by simp⟩
  case RangeCheck =>
    simp only [measure,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,first,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk] at done
    obtain ⟨_,second,done⟩ := done
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,u,one,r,two,rfl⟩ := done
    obtain ⟨good,next⟩ := operandSound all first
    obtain ⟨good',next⟩ := operandSound next second
    have last : r.every small = true := assignEvery (assignEvery next good one) good' two
    exact ⟨last,by simp⟩

/-! Payload placement. -/

theorem placed {l : Nat} (ok : assign s ⟨l,[]⟩ v = some t) :
    t.locals[l]? = some v ∧ ∀ j, j ≠ l → t.locals[j]? = s.locals[j]? := by
  simp only [assign,locate,resolve,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨owner,path,old⟩,⟨_,_,_,rfl,_,_,eq⟩,_,_,z,changed,_,inside,rfl⟩ := ok
  cases eq
  cases changed
  have bound : l < s.locals.length := by simpa [guard] using inside
  exact ⟨by simp [bound],fun j ne => by simp [Ne.symm ne]⟩

def names (ps : List Part) : List Nat := ps.filterMap (·.1)

/-- Each named part lands in its own local. Every other slot is untouched. -/
theorem delivered {ps : List Part} (ok : bindAll s ps = some t) (distinct : (names ps).Nodup) :
    (∀ l x, (some l,x) ∈ ps → t.locals[l]? = some x) ∧
      ∀ j, j ∉ names ps → t.locals[j]? = s.locals[j]? := by
  induction ps generalizing s with
  | nil => cases ok; simp
  | cons q ps ih =>
    obtain ⟨b,x⟩ := q
    cases b with
    | none =>
      obtain ⟨one,two⟩ := ih ok (by simpa [names] using distinct)
      exact ⟨by simpa using one,by simpa [names] using two⟩
    | some l =>
      simp only [bindAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨u,first,rest⟩ := ok
      obtain ⟨here,other⟩ := placed first
      have parts : l ∉ names ps ∧ (names ps).Nodup := by simpa [names] using distinct
      obtain ⟨one,two⟩ := ih rest parts.2
      constructor
      · intro k y inside
        rcases List.mem_cons.mp inside with eq | later
        · cases eq; rw [two l parts.1]; exact here
        · exact one k y later
      · intro j out
        have out : j ≠ l ∧ j ∉ names ps := by simpa [names] using out
        rw [two j out.2,other j out.1]

/-- A move leaves a hole. Nothing else in the store changes. -/
theorem vacated {i : Nat} (ok : readOperand s (.Move i) = some (v,t)) :
    s.locals[i]? = some v ∧ v.live = true ∧ t.locals[i]? = some empty ∧
      ∀ j, j ≠ i → t.locals[j]? = s.locals[j]? := by
  simp only [readOperand,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,read,_,⟨_,inside,rfl⟩,rfl,rfl⟩ := ok
  obtain ⟨_,_,_,live⟩ := loadAt read
  have bound : i < s.locals.length := by simpa [guard] using inside
  exact ⟨rootLoad read,live,by simp [bound],fun j ne => by simp [Ne.symm ne]⟩

#print axioms arithFits
#print axioms computeSound
#print axioms performSound
#print axioms delivered
#print axioms vacated
end Makoto.S1.Raw.Full
