import DataBytes
import DataErasedGoal

/-! The entry theorem takes canonical program bytes and a function
    index. Its logic, admissible input and validity hypotheses agree
    with Goal.runs. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- Keep both the recursion depth and the intermediate integers small
    when comparing a large release with the canonical byte writer. -/
def packed : Nat → List UInt8 → Nat
  | 0,xs => (packQuick xs).2
  | n+1,xs =>
    if xs.length ≤ 1024 then (packQuick xs).2 else
    let first := xs.take (xs.length / 2)
    let tail := xs.drop (xs.length / 2)
    packed n first + (packed n tail <<< (8 * first.length))

theorem littleAppend (xs ys : List UInt8) :
    little (xs ++ ys) = little xs + little ys * 256^xs.length := by
  induction xs with
  | nil => simp [little]
  | cons b xs ih =>
    simp only [List.cons_append,little,ih,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_add,Nat.add_assoc]
    ac_rfl

theorem packedEq (n : Nat) (xs : List UInt8) : packed n xs = little xs := by
  induction n generalizing xs with
  | zero => simp [packed,packQuickEq,pack]
  | succ n ih =>
    rw [packed]
    split
    · simp [packQuickEq,pack]
    · simp only [ih,Nat.shiftLeft_eq,Nat.pow_mul,show 2^8 = 256 by decide]
      rw [← littleAppend,List.take_append_drop]

def wire (bs : List UInt8) : Windows.CoreBytes.Bytes := (bs.length,packed 24 bs)

theorem wireEq (bs : List UInt8) : wire bs = pack bs := by rw [wire,packedEq];rfl

def read (bs : List UInt8) : Option Program := do
  let tree ← jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) tree = some (wire bs))
  Schema.decode tree

def generate (bs : List UInt8) (i fuel : Nat) : Option (Program × Func × List Obligation) := do
  let p ← read bs
  let f ← p.fns[i]?
  let gs ← goals p f fuel
  return (p,f,gs)

theorem exactRead (bs : List UInt8) : read bs = decodeAll bs := by
  simp only [read,decodeAll,decodeAt,wireEq]

variable [Meaning] {p : Program} {f : Func} {args : List Value} {gs : List Obligation}
    {s : Store} {fuel n i : Nat} {bs : List UInt8}

theorem fromBytes {Q : Store → Value → Prop} (L : Logic p f Q)
    (made : generate bs i fuel = some (p,f,gs))
    (good : Suits p f args) (pre : Requires p f args)
    (post : ∀ t v, Promises p f args t v → Q t v)
    (valid : ∀ g ∈ gs, L.tot = true ∨ g.cls ≠ .termination → g.Valid p)
    (finite : L.tot = true → f.mayDiverge = false)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs)
    (within : ∀ code, f.body = some code → ∀ j ∈ calleesIn code, L.may j)
    (shape : typed p f s = true)
    (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧
    ∃ code, f.body = some code ∧ L.Go n [.block (machine.start code)] s := by
  simp only [generate,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,parsed,f,idx,_,made,rfl,rfl,rfl⟩ := made
  have body : f.body.isSome := by
    cases eq : f.body with
    | none =>
      simp only [goals,walk,eq,Option.bind_eq_bind,Option.bind_none] at made
      simp at made
    | some => rfl
  obtain ⟨code,fn⟩ := Option.isSome_iff_exists.mp body
  exact ⟨Raw.uniqueAt parsed,idx,code,fn,
    runs L made fn valid finite good pre post falls (within code fn) shape first⟩

#print axioms wireEq
#print axioms exactRead
#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.Erased
