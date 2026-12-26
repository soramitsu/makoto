import DataFullConserve
import DataFullRule

/-! Execution from package bytes and value arguments. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

abbrev Result := Outcome Window Store Value Fault
abbrev Good := Answer Window Store Value

def enter (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Result :=
  if b.depth = 0 then .rejected .limit 0 0 else
  match p.fns[fid]?, beginAt machine p fid with
  | some f, some c =>
    match init p f args with
    | some s => drive machine engine p f b n c s
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def entry (bytes : List UInt8) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Result :=
  match decode bytes with
  | some p => enter p fid args b n
  | none => .rejected .invalid 0 0

def Begins (p : Program) (fid : Nat) (args : List Value) (b : Budget)
    (f : Func) (c : Config Window) (s : Store) : Prop :=
  0 < b.depth ∧ p.fns[fid]? = some f ∧ beginAt machine p fid = some c ∧
    beginAt source p fid = some (erase machine c) ∧ init p f args = some s

def Ensures (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) (out : Good) :=
  ∃ f c s, Begins p fid args b f c s ∧ Correct machine engine p f b c s out ∧
    Raw.run source p b (erase machine c) out.choices = (.returned,erase machine out.state) ∧
    drive source engine p f b n (erase machine c) s =
      .success ⟨erase machine out.state,out.memory,out.value,out.choices,out.history⟩ ∧
    out.memory.ids = [] ∧ out.value.live = true ∧ fits p false 64 f.ret out.value = true ∧
    (out.value.owners ++ out.memory.retired).Perm (args.flatMap Value.owners) ∧
    (out.value.owners ++ out.memory.retired).Nodup ∧
    ∀ pre post, out.choices = pre ++ post →
      continuing (Raw.run machine p b c pre).1 = true ∨
        Raw.run machine p b c pre = (.returned,out.state)

variable {p : Program} {f : Func} {fid n : Nat} {args : List Value} {b : Budget}
variable {c z : Config Window} {s t : Store} {out : Good} {bytes : List UInt8}
variable {why : Fault} {i ticks : Nat}

theorem noOwners (n : Nat) : (List.replicate n empty).flatMap Value.owners = [] :=
  repeated n noHole

/-- An admitted input store is typed, complete and free of repetition. It
    has exactly the identities of the arguments. -/
theorem initialized (ok : init p f args = some s) :
    s.inventory = args.flatMap Value.owners ∧ s.inventory.Nodup ∧ typed p f s = true ∧
      s.retired = [] := by
  simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,valid,rfl⟩ := ok
  simp only [guard] at valid
  split at valid <;> try contradiction
  rename_i both
  simp only [Bool.and_eq_true,decide_eq_true_eq] at both
  exact ⟨by simp [Store.inventory,Store.ids,noOwners],both.2,both.1,rfl⟩

theorem opened (ok : enter p fid args b n = .success out) :
    ∃ f c s, Begins p fid args b f c s ∧ drive machine engine p f b n c s = .success out := by
  unfold enter at ok
  split at ok <;> try contradiction
  rename_i depth
  split at ok <;> try contradiction
  rename_i f c index start
  split at ok <;> try contradiction
  rename_i s ready
  refine ⟨f,c,s,⟨Nat.pos_of_ne_zero depth,index,start,?_,ready⟩,ok⟩
  rw [← initial machine,start]
  rfl

theorem starts (begins : Begins p fid args b f c s) :
    enter p fid args b n = drive machine engine p f b n c s := by
  obtain ⟨depth,index,start,_,ready⟩ := begins
  simp [enter,Nat.ne_of_gt depth,index,start,ready]

/-- Success from bytes. Every input box is retired or returned exactly
    once. The returned value is complete and has the declared type. -/
theorem sound (ok : entry bytes fid args b n = .success out) :
    ∃ p, (∀ q, Represents bytes q ↔ q = p) ∧ Ensures p fid args b n out := by
  unfold entry at ok
  split at ok <;> try contradiction
  rename_i p read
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
  refine ⟨p,unique read,f,c,s,begins,all,?_,?_,closed.1,closed.2.1,closed.2.2,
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

/-- Every cut of an admitted call conserves the argument identities, also
    when the run later faults or never completes within its fuel. -/
theorem reached {k : Nat} (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) :
    typed p f t = true ∧ t.inventory.Perm (args.flatMap Value.owners) ∧ t.inventory.Nodup ∧
      k + rank b z ≤ rank b c := by
  obtain ⟨inputs,distinct,shape,_⟩ := initialized begins.2.2.2.2
  obtain ⟨⟨typed',perm,unique',_⟩,bound,_⟩ := preserved lawful path shape distinct
  exact ⟨typed',by rw [← inputs]; exact perm,unique',bound⟩

/-- A rejection names the store, statement and tick where it happened. -/
theorem refused (begins : Begins p fid args b f c s)
    (bad : enter p fid args b n = .rejected why i ticks) :
    ∃ k z t, k ≤ n ∧ Live machine engine p f b k c s z t ∧
      Stops machine engine p f b (n-k) z t why i ticks ∧
      typed p f t = true ∧ t.inventory.Perm (args.flatMap Value.owners) ∧ t.inventory.Nodup := by
  rw [starts begins] at bad
  obtain ⟨k,z,t,le,path,stops⟩ := locateFailure bad
  obtain ⟨shape,perm,unique',_⟩ := reached begins path
  exact ⟨k,z,t,le,path,stops,shape,perm,unique'⟩

theorem forInputs (read : decode bytes = some p) (index : p.fns[fid]? = some f)
    (first : beginAt machine p fid = some c) (depth : 0 < b.depth) (enough : rank b c < n)
    (P : List Value → Prop) (R : List Value → Value → Store → Prop)
    (inv : List Value → Config Window → Store → Prop)
    (initial : ∀ args, P args → ∃ memory, init p f args = some memory ∧ inv args c memory)
    (rules : ∀ args, P args → Rule machine engine p f b (inv args) (R args)) :
    ∀ args, P args → ∃ out, entry bytes fid args b n = .success out ∧
      R args out.value out.memory ∧ (∀ q, Represents bytes q ↔ q = p) ∧
      Ensures p fid args b n out := by
  intro args admissible
  obtain ⟨mem,ready,start⟩ := initial args admissible
  obtain ⟨out,done,post⟩ := total (rules args admissible) start enough
  have success : entry bytes fid args b n = .success out := by
    simp [entry,read,enter,Nat.ne_of_gt depth,index,first,ready,done]
  obtain ⟨q,uniqueQ,guarantees⟩ := sound success
  have eq : q = p := (unique read q).mp ((uniqueQ q).mpr rfl)
  subst q
  exact ⟨out,success,post,unique read,guarantees⟩

#print axioms initialized
#print axioms sound
#print axioms reached
#print axioms refused
#print axioms forInputs
end Makoto.S1.Raw.Full
