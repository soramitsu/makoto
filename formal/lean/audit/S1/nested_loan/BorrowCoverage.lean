import BorrowModel
import NestedLoanFixtureTypes

/-! Check the frame-independent domain of every user function. The input
variables are bytes and lists of arbitrary length. In particular, a
successful pass on a single concrete invocation is never used in place
of a function's universal verification condition. -/
namespace Makoto.S1.Loans.Nested.Borrow.Example
open Fixture

set_option maxHeartbeats 9000000
set_option maxRecDepth 32768

variable {v : Value} {copy : Bool} {s : Frame}

theorem octet (ok : Typed types u8 v) : ∃ x : UInt8, v = byte x := by
  cases ok with
  | @int t n fits =>
    change 0 ≤ n ∧ n ≤ 255 at fits
    refine ⟨UInt8.ofNatLT n.toNat (by change n.toNat < 256; omega),?_⟩
    simp only [byte,UInt8.toNat_ofNatLT]
    rw [Int.toNat_of_nonneg fits.1]
    rfl

theorem components {i : Nat} {decl : Schema.StructDef} {a b : Schema.FieldDef}
    (shape : types[i]? = some (.Struct decl)) (fields : decl.fields = [a,b])
    (ok : Typed types (.Struct i) v) :
    ∃ x y, v = .record i [x,y] ∧ Typed types a.ty x ∧ Typed types b.ty y := by
  cases ok with
  | @record _ d xs layout len each =>
    cases shape.symm.trans layout
    rw [fields] at len each
    match xs with
    | [x,y] => exact ⟨x,y,rfl,each 0 a rfl x rfl,each 1 b rfl y rfl⟩
    | [] | [_] | _::_::_::_ => simp at len

theorem row (ok : Typed types (.Struct 0) v) : ∃ x : Row, v = x.value := by
  obtain ⟨a,b,rfl,arr,flag⟩ :=
    components (decl := rows) (a := bytesField) (b := flagField) rfl rfl ok
  obtain ⟨k,rfl⟩ := octet flag
  cases arr with
  | @array _ _ xs len each =>
    match xs with
    | [a,b,c,d,e,f] =>
      obtain ⟨a,rfl⟩ := octet (each a (by simp))
      obtain ⟨b,rfl⟩ := octet (each b (by simp))
      obtain ⟨c,rfl⟩ := octet (each c (by simp))
      obtain ⟨d,rfl⟩ := octet (each d (by simp))
      obtain ⟨e,rfl⟩ := octet (each e (by simp))
      obtain ⟨f,rfl⟩ := octet (each f (by simp))
      exact ⟨⟨a,b,c,d,e,f,k⟩,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
      simp at len

theorem callerInputs (ok : Starts (world copy) (caller 2 2) s) :
    ∃ x y, s = input x y := by
  obtain ⟨v,slot⟩ := ok.live 0 (by decide)
  have typed : Typed types (.Struct 1) v := ok.valid 0 (.Struct 1) v rfl slot
  obtain ⟨_,_,rfl,left,right⟩ :=
    components (decl := pairs) (a := leftField) (b := rightField) rfl rfl typed
  obtain ⟨x,rfl⟩ := row left
  obtain ⟨y,rfl⟩ := row right
  refine ⟨x,y,?_⟩
  funext i
  cases i with
  | zero => exact slot
  | succ n => exact ok.vacant _ (by simp [caller])

def helperArgs (a d : List Value) (b c : UInt8) : Frame
  | 0 => some (.array a)
  | 1 => some (byte b)
  | 2 => some (byte c)
  | 3 => some (.array d)
  | _ => none

theorem helperInputs (ok : Starts (world copy) (helper copy) s) :
    ∃ a d b c, s = helperArgs a d b c ∧
      Typed types (.Slice u8) (.array a) ∧ Typed types (.Slice u8) (.array d) ∧
      (copy = true → a ≠ [] ∧ d ≠ []) := by
  obtain ⟨a,ra⟩ := ok.live 0 (by cases copy <;> decide)
  obtain ⟨b,rb⟩ := ok.live 1 (by cases copy <;> decide)
  obtain ⟨c,rc⟩ := ok.live 2 (by cases copy <;> decide)
  obtain ⟨d,rd⟩ := ok.live 3 (by cases copy <;> decide)
  have va : Typed types (.Slice u8) a := ok.valid 0 (.Slice u8) _ rfl ra
  have vd : Typed types (.Slice u8) d := ok.valid 3 (.Slice u8) _ rfl rd
  obtain ⟨b,rfl⟩ := octet (ok.valid 1 u8 _ rfl rb)
  obtain ⟨c,rfl⟩ := octet (ok.valid 2 u8 _ rfl rc)
  generalize ha : a = x at va
  generalize hd : d = y at vd
  cases va with
  | @slice _ xs ta =>
    cases vd with
    | @slice _ ys td =>
      subst a d
      refine ⟨xs,ys,b,c,?_,.slice ta,.slice td,?_⟩
      · funext i
        match i with
        | 0 => exact ra
        | 1 => exact rb
        | 2 => exact rc
        | 3 => exact rd
        | _+4 => exact ok.vacant _ (by simp [helper])
      · rintro rfl
        obtain ⟨_,_,xa⟩ := ok.positive 0 (by decide)
        obtain ⟨_,_,xd⟩ := ok.positive 3 (by decide)
        cases xa.symm.trans ra
        cases xd.symm.trans rd
        exact ⟨nofun,nofun⟩

theorem indexZero {v : Value} {xs : List Value} {n i : Nat}
    (live : Typed types (.Slice u8) (.array (v::xs))) (read : s i = some (.array (v::xs)))
    (vacant : s n = none) (dst : localTy (helper true).slots n = some (.Int .Usize))
    (free : writable (helper true).formals n = true) :
    advance types (helper true).slots (helper true).formals s (.bounds n (usize 0) ⟨i,[]⟩) =
      some (setSlot s n (some (.num .usize 0))) := by
  have measured : extent s ⟨i,[]⟩ = some (v::xs).length := by
    simp [extent,readView,view,read,descend,readable live,Value.elems]
  have zero : number s (usize 0) = some 0 := rfl
  simp [advance,zero,measured,fresh,vacant,dst,free,guard]

theorem helperOK (ok : Starts (world copy) (helper copy) s) :
    pass (world copy) 6 5 s = true := by
  obtain ⟨a,d,b,c,rfl,ta,td,required⟩ := helperInputs ok
  cases copy with
  | false => rfl
  | true =>
    obtain ⟨left,right⟩ := required rfl
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil left
    obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil right
    have fx : Typed types u8 x := by cases ta with | slice each => exact each _ List.mem_cons_self
    have fy : Typed types u8 y := by cases td with | slice each => exact each _ List.mem_cons_self
    obtain ⟨x,rfl⟩ := octet fx
    obtain ⟨y,rfl⟩ := octet fy
    let s := helperArgs (byte x::xs) (byte y::ys) b c
    let t := setSlot s 4 (some (.num .usize 0))
    have readA := indexZero (s := s) (n := 4) (i := 0) ta rfl rfl rfl rfl
    have readD := indexZero (s := t) (n := 5) (i := 3) td rfl rfl rfl rfl
    change (match scan types (helper true).slots (helper true).formals (helper true).setup s with
            | none => false | some _ => true) = true
    change (match (advance _ _ _ _ (.bounds 4 (usize 0) ⟨0,[]⟩)).bind
        (scan types (helper true).slots (helper true).formals ((helper true).setup.drop 1)) with
            | none => false | some _ => true) = true
    rw [readA,Option.bind_some]
    change (match (advance types (helper true).slots (helper true).formals t
         (.bounds 5 (usize 0) ⟨3,[]⟩)).bind
         (scan types (helper true).slots (helper true).formals ((helper true).setup.drop 2)) with
            | none => false | some _ => true) = true
    rw [readD,Option.bind_some]
    rfl

theorem covered (copy : Bool) : Covers (world copy) := by
  intro i f lookup s start
  match i with
  | 5 =>
    cases lookup
    exact helperOK start
  | 6 =>
    cases lookup
    obtain ⟨x,y,rfl⟩ := callerInputs start
    exact callOK copy x y
  | 7 => cases lookup; rfl
  | 0 | 1 | 2 | 3 | 4 | _+8 => contradiction

theorem start (copy : Bool) (hi pos : Nat) (x y : Row) :
    Starts ((model copy hi pos).world id) (caller hi pos) (input x y) := by
  refine ⟨?_,?_,?_,by simp [caller]⟩
  · intro i ty v decl haveV
    cases i with
    | zero =>
      cases decl
      cases haveV
      have layout : Declared ⟨types,(caller 2 2).slots,(helper false).slots⟩ rows pairs :=
        by constructor <;> rfl
      exact layout.call false x y 0 (.Struct 1) _ rfl rfl
    | succ => contradiction
  · intro i mem
    simp [caller] at mem
    subst i
    exact ⟨_,rfl⟩
  · intro i miss
    cases i with
    | zero => exact False.elim (miss List.mem_cons_self)
    | succ => rfl

theorem observedOutput (copy : Bool) (x y : Row) :
    ∃ t, Result (world copy) 6 (caller 2 2) (input x y) t ∧
      t 0 = some (output copy x y) ∧
      ∀ out flow g, Run (strict (world copy)) ((strict (world copy)).lookup 6).body
        (some (input x y)) out flow g → g ∧ (flow = .cut ∨ out = some t ∧ flow = .ret .unit) := by
  obtain ⟨_,t,result,_,safe,_,_⟩ :=
    (entire (covered copy)).2.2 6 (caller 2 2) rfl _ (start copy 2 2 x y)
  refine ⟨t,result,?_,safe⟩
  let ordinary : Order := fun _ ls => ls
  have same : (interpret (world copy) ordinary 2 6 (input x y)).bind (· 0) =
      some (output copy x y) := by cases copy <;> rfl
  obtain ⟨u,ran,got⟩ := Option.bind_eq_some_iff.mp same
  cases result.trace.exact (fun _ _ => .refl _) ran
  exact got

theorem refused (copy : Bool) (hi pos : Nat)
    (bad : ∀ x y, pass ((model copy hi pos).world id) 7 6 (input x y) = false) :
    ¬ Covers ((model copy hi pos).world id) := by
  intro all
  let row : Row := ⟨0,0,0,0,0,0,0⟩
  have ok := all 6 (caller hi pos) rfl _ (start copy hi pos row row)
  exact Bool.noConfusion ((bad row row).symm.trans ok)

end Makoto.S1.Loans.Nested.Borrow.Example
