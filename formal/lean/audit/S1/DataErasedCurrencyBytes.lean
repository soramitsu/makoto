import DataErasedCurrencyEntry

/-! Extract the returned machine word, the saved suffix and the exact
    canonical amount from the contract and the original stack run. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Interleaved
open Little (buffer)
open Varint.Public (imageBuffer octets survives bytesOf valueType)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000
attribute [local instance] money

def Produced (xs : List UInt8) (m : Int) (out : Calls.Good) : Prop :=
  let n := extent m
  out.value = Full.number n .Usize ∧ 4 ≤ n ∧ n ≤ 40 ∧ n ≤ xs.length ∧
    ∃ ys : List UInt8, slot out.memory.live.store 1 = buffer ys ∧ ys.length = xs.length ∧
      Canonical (octets (ys.take n.toNat)) ∧ amount (octets (ys.take n.toNat)) = m ∧
      ys.drop n.toNat = xs.drop n.toNat

variable {p : Program} {f : Func} {bs : List UInt8} {fuel : Nat} {code : Block}
    {m : Int} {xs : List UInt8} {b : Budget} {n : Nat} {out : Calls.Good}

theorem intact (ok : signature p f = true) (index : p.fns[10]? = some f)
    (run : Calls.Ensures p 10 (arguments m xs) b n out)
    (long : Calls.Lengths (project p) (Table.layout f) (arguments m xs) out) :
    ∃ ys, slot out.memory.live.store 1 = buffer ys ∧ ys.length = xs.length := by
  simp only [signature,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨modes,_,_,_,decl⟩,_⟩,_⟩ := ok
  have loan : 1 ∈ Calls.mutsOf f := by rw [Calls.mutsOf,parameters modes];decide
  obtain ⟨ys,data⟩ := bytesOf (survives index loan decl run)
  obtain ⟨d,here,ty⟩ := Option.map_eq_some_iff.mp decl
  obtain ⟨v,slot',len⟩ := long 1 loan d here (by rw [ty];rfl)
  rw [slot,slot',Option.getD_some] at data
  rw [data] at len
  exact ⟨ys,by rw [slot,slot',Option.getD_some,data],by simpa [Calls.sizes,arguments,buffer,Value.children] using len⟩

theorem unchanged {ys : List UInt8} {k : Int} (len : ys.length = xs.length)
    (same : slice (octets ys) k (octets ys).length = slice (octets xs) k (octets ys).length) :
    ys.drop k.toNat = xs.drop k.toNat := by
  have cut : ∀ zs : List UInt8, slice (octets zs) k (octets zs).length = octets (zs.drop k.toNat) := by
    intro zs
    simp [slice,octets]
    exact List.take_of_length_le (by simp)
  rw [cut,show (octets ys).length = (octets xs).length by simp [octets,len],cut] at same
  exact (List.map_inj_right (f := fun a : UInt8 => Image.int a.toNat)
    (by intro a b eq;apply UInt8.toNat_inj.mp;exact Int.ofNat_inj.mp (by simpa [Image.int] using eq))).mp same

theorem returned (ok : signature p f = true) (index : p.fns[10]? = some f)
    (run : Calls.Ensures p 10 (arguments m xs) b n out)
    (long : Calls.Lengths (project p) (Table.layout f) (arguments m xs) out)
    (spec : Emitted (arguments m xs) out.memory.live.store out.value) :
    Produced xs m out := by
  obtain ⟨ys,data,len⟩ := intact ok index run long
  obtain ⟨⟨found,inBounds⟩,canonical,dec,fit,same⟩ := spec
  simp only [signature,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,ty,_⟩,_⟩,_⟩ := ok
  simp [inputs,arguments,numeral] at found
  rw [found,Image.numInt] at fit
  rw [found,Image.numInt,data,imageBuffer] at inBounds canonical dec same
  have lo : 4 ≤ extent m := by unfold extent;have := Decimal.positive (m/100);omega
  refine ⟨Varint.Public.restored (valueType index ty run) found,lo,fit,by simpa [octets,len] using inBounds,
    ys,data,len,?_,?_,?_⟩
  · simpa [slice,octets] using canonical
  · simpa [slice,octets,inputs,arguments,numeral,Image.int] using dec
  · exact unchanged len (by simpa [inputs,arguments,imageBuffer] using same)

theorem fromBytes (ok : inspect bs fuel = some (p,f,code)) (input : ValidInput m xs) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[10]? = some f ∧ f.body = some code ∧
    (∀ i ∈ [0,1,2,3,4,5,6,7,8], Equation p i) ∧
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
      rank b (first 10 code) < n →
        ∃ out, Calls.entryAt (bs.length+1) bs 10 (arguments m xs) b n = .success out ∧
          Produced xs m out ∧ Promises p f (arguments m xs) out.memory.live.store out.value ∧
          Calls.Ensures p 10 (arguments m xs) b n out := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
  obtain ⟨⟨p,rows⟩,done,f,index,code,body,_,⟨⟨orig,table⟩,big⟩,rfl,rfl,rfl⟩ := ok
  have finite : f.mayDiverge = false := (of_decide_eq_true
    ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp orig).1).1).2.2.1
  obtain ⟨good,pre⟩ := ready table big input
  have info := verified done
  obtain ⟨d,t,exec⟩ := member done (by decide) index body finite good pre
  refine ⟨info.unique,index,body,info.equations,d,t,fun b depth steps n enough => ?_⟩
  obtain ⟨out,ran,post,runtime,len⟩ := exec b depth steps n enough
  have value := (emitted table).mp post
  exact ⟨out,ran,returned orig index runtime len value,(emitted orig).mpr value,runtime⟩

#print axioms intact
#print axioms unchanged
#print axioms returned
#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.Erased.Currency
