import DataFullRun
import DataFullFaults

/-! Two complete symbolic runs. A switch takes one of two boxes out of an
    enum and drops the other, for all box names and payloads. A shift returns
    or faults according to its count, for all operands. -/
namespace Makoto.S1.Raw.Full.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

def span : Span := ⟨0,0,0⟩
def owner : Ty := .Box .Bool

def local' (name : String) (t : Ty) : LocalDecl := ⟨.Source name 0,t,false,false,span⟩

def full : Block := [⟨.Let 2 (.Some (.Move 1)),2,span⟩,⟨.Return (some (.Move 2)),3,span⟩]
def bare : Block := [⟨.Let 2 .None,4,span⟩,⟨.Return (some (.Move 2)),5,span⟩]

def arms : List SwitchArm :=
  [⟨.Bind 1 [none,some 1],full⟩,⟨.Bind 0 [],bare⟩]

def code : Block := [⟨.Switch (.Move 0) arms,1,span⟩]

/-- `match p { Two(_,b) => Some(b), Empty => None }` -/
def fn : Func :=
  ⟨⟨"main","second"⟩,true,false,false,false,[],[⟨0,.Value⟩],.Option owner,
    [local' "p" (.Enum 0),local' "b" owner,local' "r" (.Option owner)],
    [],[],none,[],[],some code,none,false,span⟩

def parcel : TypeDef := .Enum ⟨⟨"main","Parcel"⟩,["Empty","Two"],[[],[owner,owner]],none,span⟩
def program : Program := ⟨"parcel",[],[parcel],[],[],[],[fn],[],none⟩
def budget : Budget := ⟨3,1⟩

def cursor (code : Block) (k n : Nat) (rest : Spine Window) : Config Window :=
  ⟨⟨0,.block ⟨code,k⟩::rest,false,false⟩,[],n⟩

def outer : Spine Window := [.block ⟨code,1⟩]

variable (a b : Nat) (x y : Bool)

def two : Value := .node (.variant 0 1) [boxed a (bit x),boxed b (bit y)]
def bareValue : Value := .node (.variant 0 0) []
def kept : Value := boxed b (bit y)

def s0 : Store := ⟨[two a b x y,empty,empty],[],[]⟩
def s1 : Store := ⟨[empty,kept b y,empty],[a],[]⟩
def s2 : Store := ⟨[empty,empty,.node .some [kept b y]],[a],[]⟩
def s3 : Store := ⟨[empty,empty,empty],[a],[]⟩

def region : Config Window → Store → Prop := fun c s =>
  (c = cursor code 0 0 [] ∧ s = s0 a b x y) ∨
  (c = cursor full 0 1 outer ∧ s = s1 a b y) ∨
  (c = cursor full 1 2 outer ∧ s = s2 a b y)

def result : Value → Store → Prop := fun v t => v = .node .some [kept b y] ∧ t.retired = [a]

theorem split : perform fn (s0 a b x y) (.Switch (.Move 0) arms) =
    .ok {data := s1 a b y, advice := {arm := 0}} := by
  simp [perform,select,arms,readOperand,load,locate,resolve,get,s0,two,s1,kept,Value.every,
    filled,boxed,bit,guard,must,Store.replace,pick,accepts,tagOf,parts,lost,bindAll,
    assign,patch,Value.owners,Kind.owns,bind,Except.bind,pure,Except.pure]

theorem wrapOne : perform fn (s1 a b y) (.Let 2 (.Some (.Move 1))) = .ok {data := s2 a b y} := by
  simp [perform,compute,readOperand,load,locate,resolve,get,s1,s2,kept,Value.every,filled,
    boxed,bit,guard,must,Store.replace,assign,patch,Value.owners,Kind.owns,bind,Except.bind,
    pure,Except.pure]

theorem give : perform fn (s2 a b y) (.Return (some (.Move 2))) =
    .ok {data := s3 a, result := some (.node .some [kept b y])} := by
  simp [perform,readOperand,load,locate,resolve,get,s2,s3,kept,Value.every,filled,
    boxed,bit,guard,must,Store.replace,bind,Except.bind,pure,Except.pure]

theorem finished : finish program fn (s3 a) (.node .some [kept b y]) = true := by
  simp [finish,s3,kept,Store.ids,empty,Value.owners,Kind.owns,Value.every,filled,boxed,bit,
    fn,owner,fits]

theorem certificate : Rule machine engine program fn budget (region a b x y) (result a b y) := by
  intro c s h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,split a b x y,rfl,.inl ⟨rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
  · exact ⟨_,wrapOne a b y,rfl,.inl ⟨rfl,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  · exact ⟨_,give a b y,rfl,.inr ⟨rfl,_,rfl,finished a b y,rfl,rfl⟩⟩

theorem ready (ne : a ≠ b) : init program fn [two a b x y] = some (s0 a b x y) := by
  have distinct : (s0 a b x y).inventory.Nodup := by
    simp [s0,two,Store.inventory,Store.ids,Value.owners,Kind.owns,boxed,bit,empty,ne]
  have shape : typed program fn (s0 a b x y) = true := rfl
  have live : (two a b x y).live = true := by
    simp [two,Value.every,filled,boxed,bit]
  simp only [s0] at distinct shape
  simp [init,slotKinds,guard,fn,local',live,empty] at *
  simp [s0,empty,shape,distinct]

/-- Every parcel with two different boxes. The second box is returned under
    its own name and the first is retired. -/
theorem allParcels (ne : a ≠ b) :
    ∃ out, enter program 0 [two a b x y] budget 40 = .success out ∧
      result a b y out.value out.memory ∧
      Correct machine engine program fn budget (cursor code 0 0 []) (s0 a b x y) out := by
  have begins : Begins program 0 [two a b x y] budget fn (cursor code 0 0 []) (s0 a b x y) :=
    ⟨by decide,rfl,rfl,rfl,ready a b x y ne⟩
  have distinct := (initialized begins.2.2.2.2).2.1
  have books : (engine.books (s0 a b x y)).Nodup := distinct
  obtain ⟨out,ran,post,all⟩ := contract lawful (certificate a b x y) (.inl ⟨rfl,rfl⟩) books
    (show rank budget (cursor code 0 0 []) < 40 by decide)
  exact ⟨out,(starts begins).trans ran,post,all⟩

/-- The same rule cannot return the first box. -/
theorem swapped (ne : a ≠ b) :
    ¬ Rule machine engine program fn budget (region a b x y) (result b a x) := by
  intro wrong
  obtain ⟨out,ran,post,_⟩ := allParcels a b x y ne
  have begins : Begins program 0 [two a b x y] budget fn (cursor code 0 0 []) (s0 a b x y) :=
    ⟨by decide,rfl,rfl,rfl,ready a b x y ne⟩
  obtain ⟨other,also,bad⟩ := total wrong (.inl ⟨rfl,rfl⟩)
    (show rank budget (cursor code 0 0 []) < 40 by decide)
  rw [starts begins,also] at ran
  cases ran
  have same : [a] = [b] := post.2.symm.trans bad.2
  exact ne (List.cons.inj same).1

/-! `x << n` at a signed byte. -/
def shiftBody : Block :=
  [⟨.Let 2 (.Binary .Shl (.Copy 0) (.Copy 1)),1,span⟩,⟨.Return (some (.Copy 2)),2,span⟩]
def shiftFn : Func :=
  ⟨⟨"main","shl"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],.Int .I8,
    [local' "x" (.Int .I8),local' "n" (.Int .U32),local' "r" (.Int .I8)],
    [],[],none,[],[],some shiftBody,none,false,span⟩
def shiftProgram : Program := ⟨"shift",[],[],[],[],[],[shiftFn],[],none⟩

variable (i n : Int)

def before' : Store := ⟨[number i .I8,number n .U32,empty],[],[]⟩
def after (r : Int) : Store := ⟨[number i .I8,number n .U32,number r .I8],[],[]⟩

theorem shiftReady (fi : Fits true 8 i) (fn' : Fits false 32 n) :
    Begins shiftProgram 0 [number i .I8,number n .U32] budget shiftFn
      (cursor shiftBody 0 0 []) (before' i n) := by
  have ri : Data.inRange .I8 i = true := (rangeEq .I8 i).mpr fi
  have rn : Data.inRange .U32 n = true := (rangeEq .U32 n).mpr fn'
  refine ⟨by decide,rfl,rfl,rfl,?_⟩
  simp [init,slotKinds,guard,shiftFn,local',Value.every,filled,number,empty,typed,fits,ri,rn,
    Store.inventory,Store.ids,Value.owners,Kind.owns,before']

theorem shiftStep : perform shiftFn (before' i n) (.Let 2 (.Binary .Shl (.Copy 0) (.Copy 1))) =
    (arith true 8 .Shl i n).map fun r => {data := after i n r} := by
  cases h : arith true 8 .Shl i n <;>
  simp [perform,compute,readOperand,load,locate,resolve,get,before',after,number,Value.every,
    filled,guard,must,binary,shifts,ordered,require,Data.signed,Data.bits,h,Store.replace,assign,
    patch,empty,Value.owners,Kind.owns,bind,Except.bind,pure,Except.pure,Except.map]

/-- One checked shift, for every byte and every count. The three cases are
    exclusive and cover all operands. -/
theorem allShifts (fi : Fits true 8 i) (fn' : Fits false 32 n) :
    let out := enter shiftProgram 0 [number i .I8,number n .U32] budget 40
    (8 ≤ n ∧ out = .rejected .shift 1 1) ∨
    (n < 8 ∧ ¬Fits true 8 (i * (2:Int)^n.toNat) ∧ out = .rejected .overflow 1 1) ∨
    (n < 8 ∧ Fits true 8 (i * (2:Int)^n.toNat) ∧ ∃ good, out = .success good ∧
      good.value = number (i * (2:Int)^n.toNat) .I8 ∧ good.state.ticks = 2) := by
  have low : 0 ≤ n := fn'.1
  have ran := starts (n := 40) (shiftReady i n fi fn')
  intro out
  have effect : effectAt machine engine shiftProgram shiftFn (before' i n)
      (cursor shiftBody 0 0 []).live.stack = (arith true 8 .Shl i n).map fun r =>
        {data := after i n r} := shiftStep i n
  by_cases wide : 8 ≤ n
  · refine .inl ⟨wide,?_⟩
    have bad : arith true 8 .Shl i n = .error .shift := faults.mpr ⟨rfl,by omega⟩
    rw [bad] at effect
    show enter .. = _
    rw [ran,drive,effect]
    rfl
  · have small : n < 8 := by omega
    by_cases fit : Fits true 8 (i * (2:Int)^n.toNat)
    · refine .inr (.inr ⟨small,fit,?_⟩)
      have good : arith true 8 .Shl i n = .ok (i * (2:Int)^n.toNat) := by
        simp [arith,countedOk,exactOk,low,small,fit]
      rw [good] at effect
      have ri := (rangeEq .I8 i).mpr fi
      have rn := (rangeEq .U32 n).mpr fn'
      have shape : typed shiftProgram shiftFn (after i n (i * (2:Int)^n.toNat)) = true := by
        simp [typed,shiftFn,local',after,number,fits,ri,rn,(rangeEq .I8 _).mpr fit]
      have closed : finish shiftProgram shiftFn (after i n (i * (2:Int)^n.toNat))
          (number (i * (2:Int)^n.toNat) .I8) = true := by
        simp [finish,Store.ids,shiftFn,after,number,fits,Value.owners,Kind.owns,Value.every,
          filled,(rangeEq .I8 _).mpr fit]
      have last : effectAt machine engine shiftProgram shiftFn (after i n (i * (2:Int)^n.toNat))
          (cursor shiftBody 1 1 []).live.stack = .ok {
            data := after i n (i * (2:Int)^n.toNat)
            result := some (number (i * (2:Int)^n.toNat) .I8)} := by
        show perform shiftFn _ (.Return (some (.Copy 2))) = _
        simp [perform,readOperand,load,locate,resolve,get,after,number,Value.every,filled,guard,
          must,Value.owners,Kind.owns,bind,Except.bind,pure,Except.pure]
      have fresh : spent machine budget (cursor shiftBody 0 0 []) = false := by decide
      have fresh' : spent machine budget (cursor shiftBody 1 1 []) = false := by decide
      have go : (step machine shiftProgram budget {} (cursor shiftBody 0 0 [])).status = .running ∧
          (step machine shiftProgram budget {} (cursor shiftBody 0 0 [])).state =
            cursor shiftBody 1 1 [] := ⟨rfl,rfl⟩
      have halt : (step machine shiftProgram budget {} (cursor shiftBody 1 1 [])).status =
          .returned := rfl
      show ∃ good, enter .. = .success good ∧ _
      rw [ran,drive,effect]
      simp only [fresh,Except.map,go.1,go.2,engine,shape,if_true,Bool.false_eq_true,if_false]
      rw [drive]
      simp only [engine] at last
      simp only [fresh',last,halt,shape,closed,if_true,Bool.false_eq_true,if_false,Outcome.before]
      exact ⟨_,rfl,rfl,rfl⟩
    · refine .inr (.inl ⟨small,fit,?_⟩)
      have bad : arith true 8 .Shl i n = .error .overflow :=
        faults.mpr (.inr (.inr (.inr ⟨rfl,low,by omega,fit⟩)))
      rw [bad] at effect
      show enter .. = _
      rw [ran,drive,effect]
      rfl

#print axioms allParcels
#print axioms swapped
#print axioms allShifts

end Makoto.S1.Raw.Full.Example
