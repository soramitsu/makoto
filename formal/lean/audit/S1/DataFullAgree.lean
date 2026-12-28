import DataFullRun
import DataFullFaults
import DataInvariant

/-! The earlier interpreter embeds in the extended one. Its successes keep
    their value, store, advice and history. Its language faults keep their
    class, site and tick. Theorems about successful runs therefore remain
    true of the extended interpreter at the embedded inputs. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

def upKind : Data.Tag → Kind
  | .hole => .hole
  | .unit => .unit
  | .bit b => .bit b
  | .number n t => .number n t
  | .record i => .record i
  | .array => .array
  | .box i => .box i

def up : Data.Value → Value
  | .node k xs => .node (upKind k) (xs.map up)

theorem upNode {k : Data.Tag} {xs : List Data.Value} :
    up (.node k xs) = .node (upKind k) (xs.map up) := by rw [up]

theorem upNumber {n : Int} {t : IntTy} : up (Data.number n t) = number n t := by
  simp [Data.number,number,upNode,upKind]

theorem upBit {b : Bool} : up (Data.bit b) = bit b := by simp [Data.bit,bit,upNode,upKind]

theorem upUnit : up Data.unit = unit := by simp [upNode,upKind]

theorem upEmpty : up Data.empty = empty := by simp [upNode,upKind]

def lift (s : Data.Store) : Store := ⟨s.locals.map up,s.retired,s.tickets⟩

/-- The classes of the earlier interpreter that denote a language fault.
    `trapped` meant `Unreachable` at a statement. -/
def carry : Data.Failure → Option Fault
  | .bounds => some .bounds
  | .overflow => some .overflow
  | .trapped => some .unreachable
  | .invalid | .limit => none

variable {s t : Data.Store} {v w x y : Data.Value} {q : Place} {e : Data.Failure} {e' : Fault}

theorem mapAll {α : Type} {f : Data.Value → α} {g : Value → α} : ∀ {xs : List Data.Value},
    (∀ x ∈ xs, g (up x) = f x) → (xs.map up).map g = xs.map f := by
  intro xs h
  rw [List.map_map]
  exact List.map_congr_left h

theorem upOwners : ∀ v : Data.Value, (up v).owners = v.owners
  | .node k xs => by
    have all : (xs.map up).flatMap Value.owners = xs.flatMap Data.Value.owners := by
      rw [List.flatMap_def,List.flatMap_def]
      exact congrArg _ (mapAll fun x _ => upOwners x)
    cases k <;> simp [up,upKind,Value.owners,Kind.owns,Data.Value.owners,all]

theorem upLive : ∀ v : Data.Value, (up v).live = v.live
  | .node k xs => by
    have all := mapAll (xs := xs) (g := Value.every filled) (f := Data.Value.live)
      fun x _ => upLive x
    simp only [up,Value.every,Data.Value.live,all]
    congr 1
    cases k <;> rfl

theorem upGet {path : List Nat} : get path (up v) = (Data.get path v).map up := by
  induction path generalizing v with
  | nil => rfl
  | cons i is ih =>
    cases v with
    | node k xs =>
      simp only [up,get,Data.get,List.getElem?_map]
      cases xs[i]? <;> simp [ih]

theorem upPatch {path : List Nat} : patch path (up v) (up w) = (Data.patch path v w).map up := by
  induction path generalizing v with
  | nil => rfl
  | cons i is ih =>
    cases v with
    | node k xs =>
      simp only [up,patch,Data.patch,List.getElem?_map]
      cases xs[i]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,ih]
        cases Data.patch is x w <;> simp [up,List.map_set]

theorem upNat {i n : Nat} (ok : s.nat i = some n) : (lift s).nat i = some n := by
  simp only [Data.Store.nat,Store.nat,lift,List.getElem?_map] at *
  cases h : s.locals[i]? with
  | none => rw [h] at ok; contradiction
  | some x =>
    rw [h] at ok
    obtain ⟨k,xs⟩ := x
    cases k <;> cases xs <;> try contradiction
    · rename_i n t
      cases t <;> first | contradiction | (rw [Option.map_some,upNode]; exact ok)
    · rename_i n t _ _
      cases t <;> contradiction

theorem upResolve {root : Nat} {ps : List Proj} {path out : List Nat}
    (ok : Data.resolve s root ps path v = some out) :
    resolve (lift s) root ps path (up v) = some out := by
  induction ps generalizing path v with
  | nil => exact ok
  | cons r ps ih =>
    obtain ⟨k,xs⟩ := v
    cases r <;> cases k <;> try contradiction
    case Field.record i id =>
      simp only [Data.resolve,resolve,up,upKind,List.getElem?_map,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨x,found,rest⟩ := ok
      exact ⟨up x,by simp [found],ih rest⟩
    case Deref.box id =>
      rcases xs with _ | ⟨x,_ | _⟩ <;> try contradiction
      simp only [Data.resolve] at ok
      simpa only [upNode,upKind,List.map_cons,List.map_nil,resolve] using ih ok
    case Index.array d =>
      simp only [Data.resolve,resolve,up,upKind,List.getElem?_map,Option.bind_eq_bind,
        Option.bind_eq_some_iff,List.length_map] at ok ⊢
      obtain ⟨i,seen,_,ticket,x,found,rest⟩ := ok
      exact ⟨(),rfl,i,upNat seen,(),ticket,up x,by simp [found],ih rest⟩

theorem upLocate {path : List Nat} (ok : Data.locate s q = some (v,path,x)) :
    locate (lift s) q = some (up v,path,up x) := by
  simp only [Data.locate,locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok ⊢
  obtain ⟨root,slot,p,res,y,seen,rfl,rfl,rfl⟩ := ok
  exact ⟨up root,by simp [lift,slot],p,upResolve res,up y,by simp [upGet,seen],rfl,rfl,rfl⟩

theorem upLoad (ok : Data.load s q = some v) : load (lift s) q = some (up v) := by
  simp only [Data.load,load,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok ⊢
  obtain ⟨⟨root,path,x⟩,found,_,live,rfl⟩ := ok
  exact ⟨_,upLocate found,(),by rw [upLive]; exact live,rfl⟩

theorem upReplace {i : Nat} (ok : s.replace i v = some t) :
    (lift s).replace i (up v) = some (lift t) := by
  simp only [Data.Store.replace,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok ⊢
  obtain ⟨_,inside,rfl⟩ := ok
  exact ⟨(),by simpa [lift] using inside,by simp [lift,List.map_set]⟩

theorem upAssign (ok : Data.assign s q v = some t) :
    assign (lift s) q (up v) = some (lift t) := by
  simp only [Data.assign,assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨⟨root,path,old⟩,found,_,both,next,changed,stored⟩ := ok
  exact ⟨_,upLocate found,(),by rw [upLive,upOwners]; exact both,up next,
    by rw [upPatch,changed]; rfl,upReplace stored⟩

theorem upDrop (ok : Data.dropAt s q = some t) : dropAt (lift s) q = some (lift t) := by
  simp only [Data.dropAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,⟨root,path,old⟩,found,_,both,next,changed,u,stored,rfl⟩ := ok
  have live : old.live = true := by
    have : old.live = true ∧ old.owners ≠ [] := by simpa [guard] using both
    exact this.1
  have whole := uncut (upLocate found)
  have write : patch path (up root) empty = some (up next) := by
    have := upPatch (v := root) (w := Data.empty) (path := path)
    rw [upEmpty,changed] at this
    exact this
  have move : (lift s).replace q.localId (up next) = some (lift u) := upReplace stored
  have got : take (lift s) q false = some (up old,lift u) := by
    have no : partly q false = false := by simp [partly,whole]
    simp only [take,no,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq]
    exact ⟨_,upLocate found,(),by simp [guard,upLive,live],_,write,_,move,rfl⟩
  simp only [Data.Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at stored
  obtain ⟨_,_,rfl⟩ := stored
  simp only [dropTakes,got,Option.bind_eq_bind,Option.bind_some,Option.pure_def,upOwners]
  rfl

theorem upConstant {k : ConstVal} (ok : Data.constant k = some v) : constant k = some (up v) := by
  cases k <;> try contradiction
  case Int =>
    simp only [Data.constant,constant,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok ⊢
    obtain ⟨i,read,_,inside,rfl⟩ := ok
    exact ⟨i,read,(),inside,upNumber.symm⟩
  case Bool => cases ok; rw [upBit]; rfl
  case Unit => cases ok; rw [upUnit]; rfl

theorem upOperand {o : Operand} (ok : Data.readOperand s o = some (v,t)) :
    readOperand (lift s) o = some (up v,lift t) := by
  cases o <;>
    simp only [Data.readOperand,readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok ⊢
  case Const => obtain ⟨x,read,rfl,rfl⟩ := ok; exact ⟨up x,upConstant read,rfl,rfl⟩
  case Copy =>
    obtain ⟨x,read,_,free,rfl,rfl⟩ := ok
    exact ⟨up x,upLoad read,(),by rw [upOwners]; exact free,rfl,rfl⟩
  case Move =>
    obtain ⟨x,read,_,_,u,stored,rfl,rfl⟩ := ok
    exact ⟨up x,upLoad read,lift u,by rw [← upEmpty]; exact upReplace stored,rfl,rfl⟩

theorem upOperands {os : List Operand} {xs : List Data.Value}
    (ok : Data.readAll s os = some (xs,t)) :
    readAll (lift s) os = some (xs.map up,lift t) := by
  induction os generalizing s xs with
  | nil => cases ok; rfl
  | cons o os ih =>
    simp only [Data.readAll,readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok ⊢
    obtain ⟨⟨v,u⟩,first,⟨vs,r⟩,rest,rfl,rfl⟩ := ok
    exact ⟨_,upOperand first,_,ih rest,rfl,rfl⟩

theorem numberSame {ty : IntTy} {n : Int} :
    (Data.numberOp ty n = .ok (Data.number n ty) ∧
      exact (Data.signed ty) (Data.bits ty) n = .ok n) ∨
    (Data.numberOp ty n = .error .overflow ∧
      exact (Data.signed ty) (Data.bits ty) n = .error .overflow) := by
  unfold exact Data.numberOp
  by_cases h : Fits (Data.signed ty) (Data.bits ty) n
  · exact .inl ⟨if_pos ((rangeEq ..).mpr h),if_pos h⟩
  · exact .inr ⟨if_neg (fun g => h ((rangeEq ..).mp g)),if_neg h⟩

/-- Both interpreters agree on integers of one type for the old operators.
    Anything else was ill-formed before. -/
theorem upBinary {op : BinOp} :
    (∀ v, Data.binary op x y = .ok v → binary op (up x) (up y) = .ok (up v)) ∧
    (Data.binary op x y = .error .overflow → binary op (up x) (up y) = .error .overflow) ∧
    (∀ e, Data.binary op x y = .error e → e = .invalid ∨ e = .overflow) := by
  obtain ⟨k,xs⟩ := x
  obtain ⟨l,ys⟩ := y
  have shape : (∃ i t j, k = .number i t ∧ xs = [] ∧ l = .number j t ∧ ys = []) ∨
      Data.binary op (.node k xs) (.node l ys) = .error .invalid := by
    cases k <;> cases xs <;> try exact .inr rfl
    cases l <;> cases ys <;> try exact .inr rfl
    rename_i i t j u
    by_cases h : t = u
    · subst h; exact .inl ⟨i,t,j,rfl,rfl,rfl,rfl⟩
    · right
      simp only [Data.binary,Data.require,h,decide_false,Bool.false_eq_true,if_false]
      rfl
  rcases shape.symm with bad | ⟨i,t,j,rfl,rfl,rfl,rfl⟩
  · rw [bad]
    exact ⟨by simp,by simp,by simp⟩
  have left : up (.node (.number i t) []) = number i t := upNumber
  have right : up (.node (.number j t) []) = number j t := upNumber
  rw [left,right]
  have old : Data.require true = .ok () := rfl
  have next : ∀ f : Unit → Data.X Data.Value, ((Except.ok () : Data.X Unit) >>= f) = f () :=
    fun _ => rfl
  cases op <;> simp only [Data.binary,eq_self,decide_true,old,next]
  case Add | Sub | Mul =>
    rw [binaryNumbers rfl,if_pos (by simp [partner,shifts])]
    simp only [arith]
    rcases numberSame (ty := t) with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;>
      simp [Except.map,upNumber]
  case Eq | Ne | Lt | Le | Gt | Ge =>
    refine ⟨fun v ok => ?_,fun bad => (by contradiction),fun e bad => (by contradiction)⟩
    cases ok
    simp [binary,number,shifts,ordered,require,kin,Value.kind,same,sameAll,Value.owners,
      Kind.owns,upBit,bind,Except.bind,pure,Except.pure]
  all_goals
    exact ⟨fun v ok => (by contradiction),fun bad => (by cases bad),
      fun e bad => (by cases bad; exact .inl rfl)⟩

theorem upCompute {rv : Rvalue} (ok : Data.compute s rv = .ok (v,t)) :
    compute (lift s) rv = .ok (up v,lift t) := by
  cases rv <;> try contradiction
  all_goals
    simp only [Data.compute,Data.bindOk,Data.mustOk,Data.pureOk,Data.reqOk,Prod.mk.injEq] at ok
    simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq]
  case Use => exact upOperand ok
  case Binary =>
    obtain ⟨_,left,_,right,z,eval,rfl,rfl⟩ := ok
    exact ⟨_,upOperand left,_,upOperand right,_,upBinary.1 _ eval,rfl,rfl⟩
  case Load =>
    obtain ⟨x,read,_,free,rfl,rfl⟩ := ok
    exact ⟨_,upLoad read,(),by rw [upOwners]; exact free,rfl,rfl⟩
  case Len =>
    obtain ⟨x,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    simp only [Data.load,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨⟨root,path,x⟩,found,_,_,rfl⟩ := read
    have found := upLocate found
    rw [upNode] at found
    refine ⟨_,fullRow found rfl,?_,rfl⟩
    simp only [Nat.sub_zero,List.length_map]
    exact upNumber.symm
  case Struct =>
    obtain ⟨_,read,rfl,rfl⟩ := ok
    exact ⟨_,upOperands read,by rw [upNode]; rfl,rfl⟩
  case Array =>
    obtain ⟨_,read,rfl,rfl⟩ := ok
    exact ⟨_,upOperands read,by rw [upNode]; rfl,rfl⟩
  case Unbox o =>
    cases o <;> try contradiction
    simp only [Data.bindOk,Data.mustOk] at ok
    obtain ⟨pair,read,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    refine bindOk.mpr ⟨_,mustOk.mpr (upOperand read),?_⟩
    simp only [upNode,upKind,List.map_cons,List.map_nil]
    rfl

theorem wasMust {α : Type} {x : Option α} (bad : Data.must x = .error e) : e = .invalid := by
  cases x <;> cases bad; rfl

theorem wasBind {α β : Type} {x : Data.X α} {f : α → Data.X β} (bad : x >>= f = .error e) :
    x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error => cases bad; exact .inl rfl
  | ok a => exact .inr ⟨a,rfl,bad⟩

theorem wasNeed {b : Bool} {w : Data.Failure} (bad : Data.require b w = .error e) :
    b = false ∧ e = w := by
  cases b <;> cases bad; exact ⟨rfl,rfl⟩

/-- The old right-hand sides raised only `overflow`, where the new ones do. -/
theorem upRaises {rv : Rvalue} (bad : Data.compute s rv = .error e) :
    e = .invalid ∨ e = .overflow ∧ compute (lift s) rv = .error .overflow := by
  cases rv <;> try (cases bad; exact .inl rfl)
  case Use => exact .inl (wasMust bad)
  case Binary op left right =>
    simp only [Data.compute] at bad
    rcases wasBind bad with h | ⟨_,left,bad⟩
    · exact .inl (wasMust h)
    rcases wasBind bad with h | ⟨_,right,bad⟩
    · exact .inl (wasMust h)
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · rcases upBinary.2.2 _ h with rfl | rfl
      · exact .inl rfl
      · refine .inr ⟨rfl,?_⟩
        simp only [compute,bindError,mustOk]
        rw [Data.mustOk] at left right
        exact .inr ⟨_,upOperand left,.inr ⟨_,upOperand right,.inl (upBinary.2.1 h)⟩⟩
    · contradiction
  case Load =>
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact .inl (wasMust h)
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact .inl (wasNeed h).2
    · contradiction
  case Len =>
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact .inl (wasMust h)
    · split at bad <;> cases bad; exact .inl rfl
  case Struct | Array =>
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact .inl (wasMust h)
    · contradiction
  case Unbox o =>
    cases o <;> try (cases bad; exact .inl rfl)
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact .inl (wasMust h)
    · split at bad <;> cases bad; exact .inl rfl

def raise (d : Data.Change) : Change :=
  {data := lift d.data, advice := {condition := d.decision}, result := d.result.map up}

theorem upBranch {c : Operand} {d : Data.Change} (ok : Data.branch s c = .ok d) :
    branch (lift s) c = .ok (raise d) := by
  obtain ⟨read,none⟩ := Data.truth ok
  simp only [branch,bindOk,mustOk]
  refine ⟨_,upOperand read,?_⟩
  rw [upBit]
  simp only [bit,raise,none]
  rfl

theorem upPerform {f : Func} {k : StmtKind} {d : Data.Change} (ok : Data.perform f s k = .ok d) :
    perform f (lift s) k = .ok (raise d) := by
  cases k <;> try contradiction
  case If => exact upBranch ok
  case While | Break | Continue => cases ok; rfl
  all_goals
    simp only [Data.perform,Data.bindOk,Data.mustOk,Data.pureOk,Data.reqOk] at ok
    simp only [perform,bindOk,mustOk,pureOk,reqOk]
  case Let =>
    obtain ⟨_,calc',t,stored,rfl⟩ := ok
    exact ⟨_,upCompute calc',_,upAssign stored,rfl⟩
  case Assign =>
    obtain ⟨root,decl,_,legal,_,read,t,stored,rfl⟩ := ok
    exact ⟨root,decl,(),legal,_,upOperand read,_,upAssign stored,rfl⟩
  case Drop =>
    obtain ⟨t,gone,rfl⟩ := ok
    exact ⟨_,upDrop gone,rfl⟩
  case Return arg =>
    cases arg with
    | none =>
      cases ok
      simp only [raise,Option.map_some,upUnit]
      rfl
    | some o =>
      simp only [Data.bindOk,Data.mustOk,Data.pureOk] at ok
      obtain ⟨_,read,rfl⟩ := ok
      exact bindOk.mpr ⟨_,mustOk.mpr (upOperand read),rfl⟩
  case BoundsCheck =>
    obtain ⟨temp,decl,eq⟩ := ok
    split at eq <;> try contradiction
    rename_i k origin
    simp only [Data.bindOk,Data.mustOk,Data.reqOk] at eq
    obtain ⟨_,fixed,_,read,done⟩ := eq
    split at done <;> try contradiction
    split at done <;> try contradiction
    rename_i found
    simp only [Data.bindOk,Data.mustOk,Data.pureOk,Data.reqOk] at done
    obtain ⟨_,inside,u,stored,rfl⟩ := done
    have written := upAssign stored
    rw [upNumber] at written
    have found := upLocate found
    have whole := uncut found
    rw [upNode] at found
    refine ⟨(),by simpa [checked,decl,origin] using fixed,_,upOperand read,?_⟩
    simp only [upNode,upKind,List.map_nil,bindOk,mustOk,pureOk,reqOk]
    refine ⟨_,fullRow found rfl,(),by simpa using inside,_,written,?_⟩
    simp [records,whole,lift,raise]

/-- A fault of the old interpreter has the same class in the new one. -/
theorem upBreaks {f : Func} {k : StmtKind} (bad : Data.perform f s k = .error e)
    (real : carry e = some e') : perform f (lift s) k = .error e' := by
  have fatal : e ≠ .invalid := by rintro rfl; contradiction
  cases k <;> try (cases bad; contradiction)
  case While | Break | Continue => simp [Data.perform] at bad
  case Unreachable => cases bad; cases real; rfl
  case Let dst rv =>
    simp only [Data.perform] at bad
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · rcases upRaises h with rfl | ⟨rfl,raised⟩
      · contradiction
      · cases real
        exact bindError.mpr (.inl raised)
    · rcases wasBind bad with h | ⟨_,_,bad⟩
      · exact (fatal (wasMust h)).elim
      · contradiction
  case If =>
    simp only [Data.perform,Data.branch] at bad
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact (fatal (wasMust h)).elim
    · split at bad <;> cases bad; contradiction
  case Drop =>
    simp only [Data.perform] at bad
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact (fatal (wasMust h)).elim
    · contradiction
  case Return arg =>
    cases arg
    · cases bad
    · simp only [Data.perform] at bad
      rcases wasBind bad with h | ⟨_,_,bad⟩
      · exact (fatal (wasMust h)).elim
      · contradiction
  case Assign =>
    simp only [Data.perform] at bad
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact (fatal (wasMust h)).elim
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact (fatal (wasNeed h).2).elim
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact (fatal (wasMust h)).elim
    rcases wasBind bad with h | ⟨_,_,bad⟩
    · exact (fatal (wasMust h)).elim
    · contradiction
  case BoundsCheck dst o q =>
    simp only [Data.perform] at bad
    rcases wasBind bad with h | ⟨temp,decl,bad⟩
    · exact (fatal (wasMust h)).elim
    split at bad
    · rename_i k origin
      rcases wasBind bad with h | ⟨_,fixed,bad⟩
      · exact (fatal (wasNeed h).2).elim
      rcases wasBind bad with h | ⟨_,read,bad⟩
      · exact (fatal (wasMust h)).elim
      split at bad
      · split at bad
        · rename_i found
          rcases wasBind bad with h | ⟨_,_,bad⟩
          · obtain ⟨outside,rfl⟩ := wasNeed h
            cases real
            rw [Data.mustOk] at decl read
            rw [Data.reqOk] at fixed
            have here := upLocate found
            have seen := upOperand read
            rw [upNode] at here seen
            apply (performBreaks (by decide)).mpr
            exact ⟨rfl,by simpa [checked,decl,origin] using fixed,_,_,_,seen,fullRow here rfl,
              by simpa using outside⟩
          · rcases wasBind bad with h | ⟨_,_,bad⟩
            · exact (fatal (wasMust h)).elim
            · contradiction
        · cases bad; contradiction
      · cases bad; contradiction
    · cases bad; contradiction

theorem upFits {p : Program} {holes : Bool} : ∀ {n : Nat} {ty : Ty} {v : Data.Value},
    Data.fits p holes n ty v = true → fits p holes n ty (up v) = true := by
  intro n
  induction n with
  | zero => intro _ _ h; contradiction
  | succ n ih =>
    intro ty v ok
    unfold Data.fits at ok
    split at ok <;> try contradiction
    all_goals simp only [upNode,upKind,List.map_nil,List.map_cons,fits]
    all_goals rename_i step
    · exact ok
    · exact ok
    · cases step; exact ih ok
    · cases step; simp only [Bool.and_eq_true,List.all_eq_true] at ok
      simp only [List.length_map,Bool.and_eq_true,List.all_eq_true,List.mem_map]
      exact ⟨ok.1,by rintro _ ⟨x,inside,rfl⟩; exact ih (ok.2 x inside)⟩
    · cases step
      split at ok <;> try contradiction
      rename_i found
      simp only [Bool.and_eq_true,List.all_eq_true] at ok
      simp only [found,List.length_map,Bool.and_eq_true,List.all_eq_true]
      refine ⟨⟨ok.1.1.2,ok.1.2⟩,?_⟩
      intro pair inside
      rw [List.zip_map_left] at inside
      obtain ⟨old,mem,rfl⟩ := List.mem_map.mp inside
      exact ih (ok.2 old mem)

variable {p : Program} {f : Func} {b : Budget} {n fid : Nat} {args : List Data.Value}

theorem upTyped (ok : Data.typed p f s = true) : typed p f (lift s) = true := by
  simp only [Data.typed,typed,lift,Bool.and_eq_true,List.all_eq_true,List.length_map] at ok ⊢
  refine ⟨ok.1,?_⟩
  intro pair inside
  rw [List.zip_map_left] at inside
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp inside
  exact upFits (ok.2 old mem)

theorem upIds : (lift s).ids = s.ids := by
  simp only [Store.ids,Data.Store.ids,lift,List.flatMap_def]
  exact congrArg _ (mapAll fun x _ => upOwners x)

theorem upClosed (ok : Data.closed p f s v) : finish p f (lift s) (up v) = true := by
  simp only [finish,upIds,ok.1,upLive,ok.2.2.1,upFits ok.2.2.2,List.isEmpty_nil,Bool.and_self]

theorem upInit (ok : Data.init p f args = some s) : init p f (args.map up) = some (lift s) := by
  simp only [Data.init,init,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,List.length_map] at ok ⊢
  obtain ⟨_,len,_,params,_,ghosts,_,live,_,checked,rfl⟩ := ok
  have same : (⟨args.map up ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ : Store) =
      lift ⟨args ++ List.replicate (f.locals.length - args.length) Data.empty,[],[]⟩ := by
    simp [lift,upEmpty]
  rw [same]
  have plain : (f.locals.all fun d => !d.ghost) = true := by simpa [guard] using ghosts
  refine ⟨(),len,(),params,(),?_,(),?_,(),?_,rfl⟩
  · simp [guard,slotKindsPlain plain]
  · have all : args.all Data.Value.live = true := by simpa [guard] using live
    have : (args.map up).all Value.live = true := by
      simp only [List.all_eq_true,List.mem_map] at all ⊢
      rintro _ ⟨x,inside,rfl⟩
      rw [upLive]; exact all x inside
    simp [guard,this]
  · simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at checked ⊢
    split at checked <;> try contradiction
    rename_i both
    refine if_pos ⟨upTyped both.1,?_⟩
    simp only [Store.inventory,upIds]
    exact both.2

abbrev Old := Config Window

def upAnswer (out : Data.Answer) : Good :=
  ⟨out.state,lift out.memory,up out.value,out.choices,out.history.map lift⟩

theorem upEffect {c : Old} {d : Data.Change} (ok : Data.effect f s c.live.stack = .ok d) :
    effectAt machine engine p f (lift s) c.live.stack = .ok (raise d) := by
  cases k : c.live.stack with
  | nil => rw [k] at ok; contradiction
  | cons top rest =>
    rw [k] at ok
    cases top with
    | loop l phase first =>
      cases phase <;> simp only [Data.effect] at ok
      case head => exact upBranch ok
      all_goals cases ok; rfl
    | block w =>
      simp only [Data.effect] at ok
      simp only [effectAt,machine,advance]
      cases h : w.body[w.pc]? with
      | none => rw [h] at ok; cases ok; rfl
      | some stmt => rw [h] at ok; exact upPerform ok

theorem upFault {c : Old} (bad : Data.effect f s c.live.stack = .error e)
    (real : carry e = some e') :
    effectAt machine engine p f (lift s) c.live.stack = .error e' := by
  have fatal : e ≠ .invalid := by rintro rfl; contradiction
  cases k : c.live.stack with
  | nil => rw [k] at bad; cases bad; contradiction
  | cons top rest =>
    rw [k] at bad
    cases top with
    | loop l phase first =>
      cases phase <;> simp only [Data.effect] at bad <;> try contradiction
      rcases wasBind bad with h | ⟨_,_,bad⟩
      · exact (fatal (wasMust h)).elim
      · split at bad <;> cases bad; contradiction
    | block w =>
      simp only [Data.effect] at bad
      simp only [effectAt,machine,advance]
      cases h : w.body[w.pc]? with
      | none => rw [h] at bad; contradiction
      | some stmt => rw [h] at bad; exact upBreaks bad real

theorem upPlace (k : Spine Window) : place machine k = Data.site k := by
  cases k with
  | nil => rfl
  | cons top rest =>
    cases top with
    | loop => rfl
    | block w =>
      simp only [place,Data.site,machine,advance]
      cases w.body[w.pc]? <;> rfl

/-- A successful old run is a successful new run with the same control
    trace and the embedded store at every step. -/
theorem agrees {c : Old} {out : Data.Answer} (ok : Data.drive p f b n c s = .success out) :
    drive machine engine p f b n c (lift s) = .success (upAnswer out) := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [Data.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i d effectOk
    split at ok <;> try contradiction
    rename_i shapes
    rw [drive]
    simp only [upEffect (p := p) effectOk]
    have shapes' : engine.shape p f (raise d).data = true := upTyped shapes
    have control : (raise d).advice = Data.answer d := rfl
    split at ok <;> try contradiction
    · rename_i status none
      cases rest : Data.drive p f b n (step machine p b (Data.answer d) c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        have later := ih rest
        have empty : (raise d).result = .none := by simp [raise,none]
        simp only [unspent (.inl status),shapes',control,status,empty,if_true,
          Bool.false_eq_true,if_false]
        rw [show (raise d).data = lift d.data from rfl,later]
        rfl
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i accepted
      cases ok
      have value' : (raise d).result = some (up v) := by simp [raise,val]
      have closed' : engine.finish p f (raise d).data (up v) = true := upClosed accepted
      simp only [unspent (.inr status),shapes',control,status,value',closed',if_true,
        Bool.false_eq_true,if_false]
      rfl

/-- Old bounds and overflow faults keep their class, statement and tick,
    provided that the faulting step was itself within the step budget. -/
theorem sameFault {c : Old} {i ticks : Nat} (real : e = .bounds ∨ e = .overflow)
    (class' : carry e = some e') (paid : ticks ≤ b.steps)
    (bad : Data.drive p f b n c s = .rejected e i ticks) :
    drive machine engine p f b n c (lift s) = .rejected e' i ticks := by
  have fatal : e ≠ .invalid ∧ e ≠ .trapped ∧ e ≠ .limit := by
    rcases real with rfl | rfl <;> decide
  induction n generalizing c s with
  | zero => cases bad; exact (fatal.2.2 rfl).elim
  | succ n ih =>
    rw [Data.drive] at bad
    dsimp only at bad
    split at bad
    · rename_i failure
      cases bad
      have within : spent machine b c = false := by
        unfold spent
        split <;> simp <;> omega
      rw [drive]
      simp only [within,upFault (p := p) failure class',upPlace,Bool.false_eq_true,if_false]
    · rename_i d effectOk
      split at bad
      · rename_i shapes
        split at bad
        · rename_i status none
          cases rest : Data.drive p f b n (step machine p b (Data.answer d) c).state d.data with
          | success => rw [rest] at bad; contradiction
          | rejected x j k =>
            rw [rest] at bad
            cases bad
            have later := ih rest
            have shapes' : engine.shape p f (raise d).data = true := upTyped shapes
            have control : (raise d).advice = Data.answer d := rfl
            have empty : (raise d).result = .none := by simp [raise,none]
            rw [drive]
            simp only [upEffect (p := p) effectOk,unspent (.inl status),shapes',control,status,
              empty,if_true,Bool.false_eq_true,if_false]
            rw [show (raise d).data = lift d.data from rfl,later]
            rfl
        · split at bad <;> cases bad
          exact (fatal.1 rfl).elim
        · cases bad; exact (fatal.2.1 rfl).elim
      · cases bad; exact (fatal.1 rfl).elim

/-- Every successful byte-level run of the old interpreter transfers. -/
theorem entryAgrees {bytes : List UInt8} {out : Data.Answer}
    (ok : Data.entry bytes fid args b n = .success out) :
    entry bytes fid (args.map up) b n = .success (upAnswer out) := by
  unfold Data.entry at ok
  split at ok <;> try contradiction
  rename_i p read
  unfold Data.enter at ok
  split at ok <;> try contradiction
  rename_i depth
  split at ok <;> try contradiction
  rename_i f c index begins
  split at ok <;> try contradiction
  rename_i s ready
  simp only [entry,enter,read,if_neg depth,index,begins,upInit ready]
  exact agrees ok

/-- In particular an old invariant proof bounds the new interpreter. -/
theorem carries {I : Data.Invariant.Region} {Q : Data.Invariant.Post} {c : Old}
    (rule : Data.Invariant.Rule p f b I Q) (start : I c s) (enough : rank b c < n) :
    ∃ out, drive machine engine p f b n c (lift s) = .success (upAnswer out) ∧
      Q out.value out.memory := by
  obtain ⟨out,ok,post⟩ := Data.Invariant.total rule start enough
  exact ⟨out,agrees ok,post⟩

#print axioms upBinary
#print axioms upCompute
#print axioms upPerform
#print axioms upBreaks
#print axioms agrees
#print axioms sameFault
#print axioms entryAgrees
#print axioms carries
end Makoto.S1.Raw.Full
