import DataSuffix

/-! Start from bytes and value arguments. A successful call computes both
    the execution record and the advice consumed by the raw control model. -/
namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

def enter (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Outcome :=
  if b.depth = 0 then .rejected .limit 0 0 else
  match p.fns[fid]?, beginAt machine p fid with
  | some f, some c =>
    match init p f args with
    | some s => drive p f b n c s
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def entry (bytes : List UInt8) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Outcome :=
  match decode bytes with
  | some p => enter p fid args b n
  | none => .rejected .invalid 0 0

theorem noOwners (n : Nat) : (List.replicate n empty).flatMap Value.owners = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,Value.owners,empty]

theorem initialInventory {p : Program} {f : Func} {args : List Value} {s : Store}
    (ok : init p f args = some s) : s.inventory = args.flatMap Value.owners := by
  simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  simp [Store.inventory,Store.ids,noOwners]

theorem initialDistinct {p : Program} {f : Func} {args : List Value} {s : Store}
    (ok : init p f args = some s) : s.inventory.Nodup := by
  simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,valid,rfl⟩ := ok
  simp [guard] at valid
  exact valid.2

def Ensures (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) (out : Answer) :=
  0 < b.depth ∧ ∃ f c s, p.fns[fid]? = some f ∧
    beginAt machine p fid = some c ∧ beginAt source p fid = some (erase machine c) ∧
    init p f args = some s ∧ Correct p f b c s out ∧
    run source p b (erase machine c) out.choices = (.returned,erase machine out.state) ∧
    execute p f b n (erase machine c) s =
      .ok (erase machine out.state,out.memory,out.value,out.choices,out.history) ∧
    out.memory.retired.Perm (args.flatMap Value.owners) ∧ out.memory.retired.Nodup ∧
    ∀ pre post, out.choices = pre ++ post →
      continuing (run machine p b c pre).1 = true ∨ run machine p b c pre = (.returned,out.state)

theorem sound {bytes : List UInt8} {fid n : Nat} {args : List Value} {b : Budget} {out : Answer}
    (ok : entry bytes fid args b n = .success out) :
    ∃ p, (∀ q, Represents bytes q ↔ q = p) ∧ Ensures p fid args b n out := by
  unfold entry at ok
  split at ok <;> try contradiction
  rename_i p read
  unfold enter at ok
  split at ok <;> try contradiction
  rename_i depth
  split at ok <;> try contradiction
  rename_i f c index start
  split at ok <;> try contradiction
  rename_i s initialized
  have all := correct (initialDistinct initialized) ok
  obtain ⟨_,perm,distinct,_⟩ := all.2.2.2.2.2 _ all.2.2.2.2.1
  rw [initialInventory initialized] at perm
  simp only [Store.inventory,all.2.2.2.1.1,List.append_nil] at perm distinct
  refine ⟨p,unique read,Nat.pos_of_ne_zero depth,f,c,s,index,start,?_,initialized,
    all,?_,?_,perm,distinct,?_⟩
  · rw [← initial machine,start]
    rfl
  · rw [← projects machine,all.2.1]
    rfl
  · rw [← simulation,ok]
    rfl
  · intro pre post eq
    have streamed := all.2.1
    rw [eq,splice] at streamed
    dsimp only at streamed
    split at streamed
    · exact .inl (by assumption)
    · exact .inr streamed

#print axioms initialInventory
#print axioms sound
end Makoto.S1.Raw.Data
