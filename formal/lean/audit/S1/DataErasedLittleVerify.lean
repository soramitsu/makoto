import DataErasedLittleInput

/-! Original bytes to a returning mutable slice writer. The selected
    closure may borrow checked places, but it cannot require any disjoint
    index facts or heap preconditions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
attribute [local instance] words

def verify (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel i k : Nat)
    (ty : IntTy) : Option (Program × Func × Block) := do
  let p ← Erased.read bs
  guard (keep i && definitions p)
  let f ← p.fns[i]?
  let code ← f.body
  let q := Table.table (Table.retain p keep)
  guard (bound p f k ty && bound q (Table.layout f) k ty && wide q)
  let rows ← Table.inspect Calls.sure (Table.retain p keep) level fuel
  guard (complete rows)
  return (p,f,code)

def Entry (bs : List UInt8) (p : Program) (f : Func) (code : Block) (i k : Nat)
    (ty : IntTy) (xs : List UInt8) (a : Nat) (x : Int) : Prop :=
  let args := arguments xs a x ty
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧ f.body = some code ∧
  Equation p 3 ∧ Equation p 12 ∧
  ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
    rank b (Interleaved.first i code) < n →
    ∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
      out.value = number (a+k : Nat) .Usize ∧
      Written k args out.memory.live.store out.value ∧
      Promises p f args out.memory.live.store out.value ∧
      Calls.Ensures p i args b n out

variable {p : Program} {f : Func} {keep : Nat → Bool} {level : Nat → Nat}
    {bs xs : List UInt8} {i fuel k a : Nat} {code : Block} {ty : IntTy} {x : Int}

theorem verified (ok : verify bs keep level fuel i k ty = some (p,f,code))
    (size : xs.length < 2^64) (space : a+k ≤ xs.length) (range : Data.inRange ty x = true) :
    Entry bs p f code i k ty xs a x := by
  simp only [verify,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,read,_,⟨enabled,defs⟩,f,index,code,body,_,⟨⟨orig,spec⟩,big⟩,_,checked,_,all,rfl,rfl,rfl⟩ := ok
  have fits : xs.length ≤ most (Table.table (Table.retain p keep)) (.Int .U8) := by
    rw [most,if_pos big]
    omega
  obtain ⟨good,pre⟩ := prepared spec fits space range
  have source := orig
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at orig
  obtain ⟨⟨⟨_,ret,finite,_⟩,_⟩,_⟩ := orig
  obtain ⟨d,t,ready⟩ := Table.totalTable Calls.sureLend checked (allRows all)
    (Table.selected index enabled) body finite good pre Calls.noInput
  obtain ⟨e1,e2⟩ := equations defs
  refine ⟨Raw.uniqueAt read,index,body,e1,e2,d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,run,post⟩ := ready b depth steps n rank'
  have done := Calls.Extend.enter (Table.retained p keep) run
  have sound := Calls.ensured done
  have final := written spec post
  have result := actualResult index ret final sound
  refine ⟨out,by rw [Calls.entryRead read]; exact done,?_,final,promised source final,sound⟩
  simpa [inputs,arguments,image,number,label] using result

theorem contentsOf {s : Store} {out : Value}
    (ok : Written k (arguments xs a x ty) s out) :
    let now := (image (slot s 0)).children
    value now a ((a+k : Nat) : Int) 0 = x ∧
      Wrote (xs.map (fun b => Image.int b.toNat)) now a (a+k : Nat) := by
  obtain ⟨_,data,frame⟩ := ok
  simp [inputs,arguments,buffer,number,image,label,Image.int,octet,
    Image.children,Image.num,List.map_map,Function.comp_def] at data frame
  simpa [Image.children] using And.intro data frame

#print axioms verified
#print axioms contentsOf
end Makoto.S1.Raw.Full.Goal.Erased.Little
