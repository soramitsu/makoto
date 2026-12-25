import DataGoalSound

/-! Package bytes of any size.

`decode` reads JSON with a fixed fuel of 256 and refuses longer lists. The
relation `Represents` between bytes and a program has no such bound. Here the
fuel is a parameter. An answer does not depend on it, so the results about
bytes hold for every package that some fuel reads. -/
namespace Makoto.S1.Raw
open NativeProof Windows Schema
set_option autoImplicit false
set_option linter.unusedSectionVars false

def jsonAt (n : Nat) (bytes : List UInt8) : Option CoreJson.J := do
  let (tree,[]) ← CoreJson.read n (bytes.map fun b => Char.ofNat b.toNat) | none
  return tree

def decodeAt (n : Nat) (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt n bytes
  guard (CoreBytes.encode n tree = some (pack bytes))
  Schema.decode tree

/-- Each byte is read at most once, and each level below a byte uses one unit. -/
def decodeAll (bytes : List UInt8) : Option Program := decodeAt (bytes.length+1) bytes

theorem decodeAtFixed : decode = decodeAt 256 := rfl

theorem represents {n : Nat} {bytes : List UInt8} {p : Program} (ok : decodeAt n bytes = some p) : Represents bytes p := by
  simp only [decodeAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨tree,_,_,canonical,read⟩ := ok
  exact ⟨n,tree,by simpa [guard] using canonical,read⟩

theorem uniqueAt {n : Nat} {bytes : List UInt8} {p : Program} (ok : decodeAt n bytes = some p) :
    ∀ q, Represents bytes q ↔ q = p :=
  fun _ => ⟨fun other => other.unique (represents ok),fun e => e.symm ▸ represents ok⟩

/-- Two amounts of fuel never give two programs. -/
theorem agree {n m : Nat} {bytes : List UInt8} {p q : Program}
    (one : decodeAt n bytes = some p) (two : decodeAt m bytes = some q) : p = q :=
  (represents one).unique (represents two)

/-- The same number without deep recursion, for the evaluation of large packages. -/
def packQuick (bytes : List UInt8) : CoreBytes.Bytes :=
  (bytes.length,bytes.reverse.foldl (fun n b => b.toNat + 256*n) 0)

theorem packQuickEq (bytes : List UInt8) : packQuick bytes = pack bytes := by
  have low : bytes.reverse.foldl (fun n b => b.toNat + 256*n) 0 = little bytes := by
    rw [List.foldl_reverse]
    induction bytes with
    | nil => rfl
    | cons b bs ih => simp only [List.foldr_cons,little,ih]
  simp only [packQuick,pack,low]

namespace Full
variable {p : Program} {f : Func} {fid k n : Nat} {args : List Value} {b : Budget} {out : Full.Good} {bytes : List UInt8}
variable {code : Block} {gs : List Goal.Obligation}

/-- The run of a program that the given fuel reads from the bytes. -/
def entryAt (k : Nat) (bytes : List UInt8) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Result :=
  match decodeAt k bytes with
  | some p => enter p fid args b n
  | none => .rejected .invalid 0 0

theorem entryFixed : entry = entryAt 256 := rfl

theorem entryRead (read : decodeAt k bytes = some p) : entryAt k bytes fid args b n = enter p fid args b n := by
  simp only [entryAt,read]

/-- A run that returns has the properties of `sound`, wherever its program comes from. -/
theorem ensured (ok : enter p fid args b n = .success out) : Ensures p fid args b n out := by
  obtain ⟨f,c,s,begins,ran⟩ := opened ok
  obtain ⟨inputs,distinct,_,_⟩ := initialized begins.2.2.2.2
  have all := correct lawful distinct ran
  obtain ⟨shape,done,perm,unique',_⟩ := all.2.2.2.1
  have closed : out.memory.ids = [] ∧ out.value.live = true ∧
      fits p false 64 f.ret out.value = true := by
    simpa [engine,finish,and_assoc] using done
  have books : engine.held out.value ++ engine.books out.memory =
      out.value.owners ++ out.memory.retired := by
    simp [engine,Engine.books,closed.1]
  rw [books] at perm unique'
  refine ⟨f,c,s,begins,all,?_,?_,closed.1,closed.2.1,closed.2.2,
    by rw [← inputs]; exact perm,unique',?_⟩
  · rw [← projects machine,all.2.1]
    rfl
  · rw [← simulates,ran]
    rfl
  · intro pre post eq
    have streamed := all.2.1
    rw [eq,splice] at streamed
    dsimp only at streamed
    split at streamed
    · exact .inl (by assumption)
    · exact .inr streamed

/-- `sound` for every amount of fuel. -/
theorem soundAt (ok : entryAt k bytes fid args b n = .success out) :
    ∃ p, (∀ q, Represents bytes q ↔ q = p) ∧ Ensures p fid args b n out := by
  unfold entryAt at ok
  split at ok <;> try contradiction
  rename_i p read
  exact ⟨p,uniqueAt read,ensured ok⟩

/-- `Static.fromBytes` for every amount of fuel. -/
theorem Static.fromBytesAt (read : decodeAt k bytes = some p) (ok : accepts p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out) ∨
      ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  rw [entryRead read]
  rcases outcome (b := b) (n := n) ok index body good with ⟨out,done⟩ | bad
  · exact .inl ⟨out,done,ensured done⟩
  · exact .inr bad

namespace Goal
variable [Meaning]

/-- `fromBytes` for every amount of fuel. -/
theorem fromBytesAt (read : decodeAt k bytes = some p) (ok : Static.accepts p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out) ∨
      ∃ i ticks, entryAt k bytes fid args b n = .rejected .limit i ticks := by
  rw [entryRead read]
  have all := safe (b := b) (n := n) ok index body made valid good pre
  cases result : enter p fid args b n with
  | rejected why i ticks =>
    rw [result] at all
    exact .inr ⟨i,ticks,by rw [show why = .limit from all]⟩
  | success out =>
    rw [result] at all
    exact .inl ⟨out,rfl,all,ensured result⟩

/-- `total` for every amount of fuel. -/
theorem totalAt (read : decodeAt k bytes = some p) (ok : Static.accepts p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.Valid p) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, entryAt k bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out := by
  obtain ⟨_,closed,inv,shape⟩ := opens' (b := ⟨0,1⟩) ok index body good (by simp)
  obtain ⟨m,halts⟩ := runs (n := 0) (wholly closed.1 closed.2 (Promises p f args)) made body (fun g m _ => valid g m) (fun _ => finite) (suits good)
    pre (fun _ _ h => h) (fun _ _ => trivial) (fun _ _ => trivial) shape rfl ⟨Raw.start machine fid code,[],0⟩ rfl inv
  refine ⟨m,fun b depth enough n fuel => ?_⟩
  obtain ⟨begins,_⟩ := opens' (b := b) ok index body good depth
  obtain ⟨out,done,post⟩ := halts b (by simpa using enough) n fuel
  have ran : enter p fid args b n = .success out := by rw [starts begins,done]
  exact ⟨out,by rw [entryRead read,ran],post,ensured ran⟩

end Goal
end Full

#print axioms packQuickEq
#print axioms agree
#print axioms Full.soundAt
#print axioms Full.Static.fromBytesAt
#print axioms Full.Goal.fromBytesAt
#print axioms Full.Goal.totalAt
end Makoto.S1.Raw
