import DataErasedVarintPublicShape

/-! Read the source contract on bytes and machine words, including
    unchanged data outside the write and the cursor on an error. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

def octets (xs : List UInt8) := xs.map (fun b => Image.int b.toNat)

def encodingEnd (a : Nat) (u : UInt64) := (a : Int) + width u.toNat

def WroteValue (xs : List UInt8) (a : Nat) (u : UInt64) (out : Calls.Good) : Prop :=
  let b := encodingEnd a u
  out.value = Full.number b .Usize ∧ ∃ ys : List UInt8,
    slot out.memory.live.store 0 = buffer ys ∧
    Wrote (octets xs) (octets ys) a b ∧
    Shape (octets ys) a b ∧ Minimal (octets ys) a b ∧ eval (octets ys) a b 0 = u.toNat

def AcceptedInput (xs : List UInt8) (e a : Nat) (c : Bool) :=
  Ok (octets xs) (.int a) e (.bool c)

def ReadValue (xs : List UInt8) (e a : Nat) (c : Bool) (out : Calls.Good) : Prop :=
  let pos := slot out.memory.live.store 2
  let j := (stop (octets xs) (.int a) e (a+10)).num+1
  let x := eval (octets xs) a j 0
  (AcceptedInput xs e a c ∧ out.value = .node (.variant 3 0) [Full.number x .U64] ∧
    pos = Full.number j .Usize ∧ ((a < j ∧ j ≤ e) ∧ j - a ≤ 10) ∧
    Data.inRange .U64 x = true) ∨
  (¬AcceptedInput xs e a c ∧ (∃ reason, out.value = .node (.variant 3 1) [reason]) ∧
    pos = Full.number a .Usize)

variable {p : Program} {f : Func} {n : Nat} {b : Budget} {out : Calls.Good}
    {xs : List UInt8} {a e : Nat} {u : UInt64} {c : Bool}

theorem imageBuffer (data : List UInt8) :
    (image (buffer data)).children = octets data := by
  simp [image,buffer,label,Image.children,octets,octet,Full.number,List.map_map,Function.comp_def]

private theorem numeral (i : Int) (ty : IntTy) :
    image (Full.number i ty) = .int i := by
  simp [Full.number,image,label,Image.int]

private theorem bool (flag : Bool) : image (bit flag) = .bool flag := by
  simp [bit,image,label,Image.bool]

private theorem constructorImage (tag : Nat) (v : Value) :
    image (.node (.variant 3 tag) [v]) = .node (.variant tag) [image v] := by
  simp [image,label]

private theorem intInj {i j : Int} : Image.int i = Image.int j ↔ i = j := by
  simp [Image.int]

theorem bytesWritten (ok : writer p f = true) (index : p.fns[7]? = some f)
    (run : Calls.Ensures p 7 (putArgs xs a u) b n out)
    (good : Encoded (putArgs xs a u) out.memory.live.store out.value) :
    WroteValue xs a u out := by
  simp only [writer,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,ret,_,slice,_⟩,_⟩,_⟩ := ok
  have loan : 0 ∈ Calls.mutsOf f := by rw [Calls.mutsOf,exactParams decl];decide
  obtain ⟨ys,data⟩ := bytesOf (survives index loan slice run)
  obtain ⟨eq,_,shape,min,val,same⟩ := good
  simp [inputs,putArgs,Little.arguments,numeral,imageBuffer] at eq shape min val same
  change image out.value = .int (encodingEnd a u) at eq
  rw [eq,Image.numInt] at shape min val same
  unfold made at shape min val same
  rw [data,imageBuffer] at shape min val same
  exact ⟨restored (valueType index ret run) eq,ys,data,same,shape,min,val⟩

theorem bytesRead {q : Program} (ok : reader p f = true) (index : p.fns[8]? = some f)
    (enum : resultType p = true) (run : Calls.Ensures p 8 (readArgs xs e a c) b n out)
    (good : Decoded q (readArgs xs e a c) out.memory.live.store out.value) :
    ReadValue xs e a c out ∧ Decoded p (readArgs xs e a c) out.memory.live.store out.value := by
  simp only [reader,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,ret,_,_,_,cursorTy,_⟩,_⟩,_⟩ := ok
  have loan : 2 ∈ Calls.mutsOf f := by rw [Calls.mutsOf,paramsOf decl];decide
  have pos := survives index loan cursorTy run
  have typed := result enum (valueType index ret run)
  obtain ⟨hit,range,step,value,err⟩ := good
  refine ⟨?_,hit,range,step,?_,err⟩
  · simp [inputs,readArgs,numeral,bool,imageBuffer] at hit range step value err
    rcases typed with ⟨v,valid,decoded⟩|⟨reason,failed⟩
    · have yes : (image out.value).tag = 0 := by rw [decoded,constructorImage];rfl
      let j := (stop (octets xs) (.int a) e (a+10)).num+1
      have next := step yes
      have read := value yes
      have bounds := range yes
      have accepted : AcceptedInput xs e a c := hit.mp yes
      change cursor out.memory.live.store = .int j at next
      rw [next,Image.numInt] at read bounds
      rw [decoded,constructorImage,numeral] at read
      change Image.int v = .int (eval (octets xs) a j 0) at read
      rw [intInj] at read
      rw [read] at valid decoded
      exact .inl ⟨accepted,decoded,restored pos next,bounds,valid⟩
    · have no : (image out.value).tag = 1 := by rw [failed,constructorImage];rfl
      refine .inr ⟨?_,⟨reason,failed⟩,restored pos (err no)⟩
      exact fun accepted => by have yes := hit.mpr accepted;omega
  · intro yes
    rw [← value yes]
    rcases typed with ⟨v,valid,decoded⟩|⟨reason,failed⟩
    · rw [decoded,constructorImage]; rfl
    · rw [failed,constructorImage] at yes
      contradiction

#print axioms bytesWritten
#print axioms bytesRead
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
