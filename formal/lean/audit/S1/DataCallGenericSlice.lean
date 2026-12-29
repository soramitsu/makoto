import DataCallGenericPublished
import DataCertSteps

/-! Both symbolic bounds hold on the entry store when both
    indices name elements of the input slice. Track that store to the
    actual call in the decoded program, with no assumption of disjointness. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

namespace Published

open Exchange (byte wordTy)
variable {s : Store} {i j : Nat} {xs : List UInt8} {b : Budget}
structure Safe (xs : List UInt8) (i j : Nat) : Prop where
  bound : xs.length < 2^64
  left : i < xs.length
  right : j < xs.length

def input (xs : List UInt8) (i j : Nat) : Store := {locals := values xs i j}

theorem wellTyped (h : Safe xs i j) : fits p false 64 (.Slice byte) (array xs) = true := by
  simp [array,byte,fits,h.bound,List.all_eq_true,octet,number,byteOk]

theorem admissible (h : Safe xs i j) : Static.Admissible p entry (values xs i j) := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|_|_|k) v d a b
    · cases a; cases b; exact wellTyped h
    · cases a; cases b; simpa [entry,size,wordTy,number,fits] using inputSize (Nat.lt_trans h.left h.bound)
    · cases a; cases b; simpa [entry,size,wordTy,number,fits] using inputSize (Nat.lt_trans h.right h.bound)
    · simp [values] at a
  · simp [values,liveSlice,size,number,Value.live,Value.every,filled]
  · simp [values,noOwners,size,number,Value.owners,Kind.owns]

theorem prepared (h : Safe xs i j) : prepare p entry (values xs i j) = some (input xs i j) :=
  ready (checkedAll accepted 1 entry rfl rfl) (admissible h)

theorem sliceImage (h : Safe xs i j) : Fit p true (.Slice byte) (image (array xs)) := by
  have bound : most p byte = 2^64-1 := by rfl
  simp only [array,image,label,Option.getD_some]
  refine .slice (fun _ => ?_) ?_
  · rw [List.length_map,List.length_map,bound]
    have := h.bound
    omega
  · simp only [List.mem_map]
    rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    simp only [octet,number,image,label,Option.getD_some,List.map_nil]
    exact .int (fun _ => byteOk x)

theorem describes [Meaning] (h : Safe xs i j) :
    (point i j).Describes p entry (input xs i j) := by
  let ρ := seed p (values xs i j)
  have meaning : contents.val p ρ = image (array xs) := by
    have right : Fit p false (.Slice byte) (inputs (values xs i j) 0) := (sliceImage h).loose
    simp only [contents,Term.valVar,ρ,seed,if_pos right]
    rfl
  have len : (contents.val p ρ).children.length = xs.length := by
    rw [meaning]
    simp [image,array]
  refine ⟨?_,(fun _ => xs.length),ρ,⟨seeded,?_,?_,(Calls.prepared (prepared h)).2.2.2.2.2,?_⟩,?_⟩
  · rintro (_|_|_|k) t present
    · contradiction
    · change some (size i) ≠ some empty
      intro eq; cases eq
    · change some (size j) ≠ some empty
      intro eq; cases eq
    · simp [index,entry] at present
  · simp [point,within,len,h.left,h.right]
  · rintro (_|_|_|k) t r
    · cases r
      rw [meaning]
      exact ⟨_,_,rfl,rfl,sliceImage h,imageSees (Static.fitsHas (wellTyped h))⟩
    · cases r
      refine ⟨_,_,rfl,rfl,.int (fun _ => inputSize (Nat.lt_trans h.left h.bound)),.node rfl rfl ?_⟩
      rintro (_|k) <;> simp
    · cases r
      refine ⟨_,_,rfl,rfl,.int (fun _ => inputSize (Nat.lt_trans h.right h.bound)),.node rfl rfl ?_⟩
      rintro (_|k) <;> simp
    · simp [point] at r
  · rintro (_|_|_|k) t d ty r decl shape
    · cases r; exact len
    · cases decl; contradiction
    · cases decl; contradiction
    · simp [entry] at decl
  · simp [point]

def cfg (n : Nat) : Config Window := ⟨⟨1,[.block ⟨body,n⟩],false,false⟩,[],n⟩

inductive At (xs : List UInt8) (i j : Nat) (b : Budget) : Config Window → State → Prop where
  | begin : At xs i j b (cfg 0) (boot entry 1 (input xs i j) b)
  | returning (s : State) : At xs i j b (cfg 1) s

theorem locates [Meaning] {z : Config Window} {t : State} (h : Safe xs i j) (atPc : At xs i j b z t) :
    Located [point i j] p z t := by
  intro w k x next dst target actual ghosts f g top found kind fn _
  cases atPc <;> cases top <;> cases found <;> cases kind
  cases fn
  exact ⟨point i j,by simp,rfl,rfl,rfl,rfl,describes h⟩

theorem preserve {z : Config Window} {t : State} {d : Change} (atPc : At xs i j b z t)
    (go : Go machine engine p entry b z t d) : At xs i j b (step machine p b d.advice z).state d.data := by
  rcases go with ⟨_,_,running,_⟩
  cases atPc with
  | begin =>
    have fn : p.fns[0]? = some builtin := rfl
    have no : builtin.body = none := rfl
    simp [cfg,step,dispatch,machine,Raw.advance,body,fetch,locking,plan,invoke,fn,no]
    repeat' split
    all_goals exact .returning _
  | returning =>
    simp [cfg,step,dispatch,machine,Raw.advance,body,fetch,locking,plan] at running
    repeat' split at running
    all_goals contradiction

def tracks [Meaning] {c : Config Window} (h : Safe xs i j) (m : Store)
    (begins : Begins p 1 (values xs i j) b entry c m) :
    Tracks [point i j] p entry b c (boot entry 1 m b) := by
  obtain ⟨_,_,pc,_,start⟩ := begins
  have init : beginAt machine p 1 = some (cfg 0) := rfl
  rw [init] at pc
  rw [prepared h] at start
  cases pc
  cases start
  exact ⟨At xs i j b,.begin,locates h,preserve⟩

def wire : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode p) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

theorem decoded : decodeAt 256 wire = some p := by evaluate

theorem certified (h : Safe xs i j) (b : Budget) (n : Nat) :
    (∀ q, Represents wire q ↔ q = p) ∧
    ((∃ out, entryAt 256 wire 1 (values xs i j) b n = .success out ∧
        Ensures p 1 (values xs i j) b n out ∧ Lengths p entry (values xs i j) out) ∨
      ∃ why k ticks, entryAt 256 wire 1 (values xs i j) b n = .rejected why k ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine Separation.fromBytes (points := [point i j]) (code := body) decoded accepted rfl rfl
    (admissible h) ?_ (fun _ m begins => tracks h m begins)
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact valid i j

#print axioms admissible
#print axioms describes
#print axioms locates
#print axioms preserve
#print axioms decoded
#print axioms certified

end Published
end Makoto.S1.Raw.Full.Calls.Separation.Generic
