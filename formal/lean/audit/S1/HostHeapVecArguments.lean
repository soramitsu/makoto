import HostHeapStaticVecDrive

/-! Check backing names in every argument, including nested containers.
    The compiler's ordinary call preparation still enforces types,
    live values and unique ownership. -/
namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {s t : Store}
  {m : Calls.State} {a : HostReserve.Site} {k : StmtKind} {j : Nat}

def label : Kind → Nat → Bool
  | .vec old cap,_ => old.isSome == decide (0 < cap)
  | _,_ => true

def arguments (p : Schema.Program) (f : Func) (args : List Full.Value) : Option Store := do
  guard (args.all (Full.Value.every label))
  Calls.prepare p f args

theorem unpack (ok : arguments p f args = some s) :
    Calls.prepare p f args = some s ∧ s.every label = true := by
  simp only [arguments,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,names,prep⟩ := ok
  refine ⟨prep,?_⟩
  obtain ⟨rfl,_⟩ := Calls.prepared prep
  simp only [Store.every,List.all_append,names,Bool.true_and,List.all_eq_true]
  intro v mem
  rw [List.eq_of_mem_replicate mem]
  simp [Full.empty,Full.Value.every,label]

theorem whole (valid : s.every label = true) (j : Nat) : storage s j = true := by
  unfold storage
  split
  · rename_i old cap xs slot
    have named := List.all_eq_true.mp valid _ (List.mem_of_getElem? slot)
    rw [Full.Value.every] at named
    exact (Bool.and_eq_true_iff.mp named).1
  · rfl

theorem projection {q : Schema.Place} {root x : Full.Value} {path : List Nat}
    (valid : s.every label = true) (hit : locate s q = some (root,path,x)) :
    x.every label = true :=
  getEvery (List.all_eq_true.mp valid root (List.mem_of_getElem? (atPlace hit).1)) (atPlace hit).2

theorem vectorAt {q : Schema.Place} {root : Full.Value} {path : List Nat}
    {old : Option Nat} {cap : Nat} {xs : List Full.Value}
    (valid : s.every label = true)
    (hit : locate s q = some (root,path,.node (.vec old cap) xs)) :
    old.isSome = decide (0 < cap) ∧ ∀ v ∈ xs, v.every label = true := by
  simpa [Full.Value.every,label] using projection valid hit

theorem reserveEvery (valid : m.live.store.every label = true)
    (ready : HostReserve.Ready p m k a) (yes : Bool) (id : Nat) :
    (HostReserve.write m.live.store a (choose a yes) id).every label = true := by
  let d := choose a yes
  have after := storageAfter ready yes id
  unfold storage at after
  rw [(slots ready d id).2.1] at after
  have before := List.all_eq_true.mp valid _ (List.mem_of_getElem? ready.source)
  have typed : (a.value (name a d id) d.cap).every label = true := by
    simp only [Site.value,Full.Value.every,Bool.and_eq_true] at before ⊢
    exact ⟨after,before.2⟩
  have done := replaces ready d id
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
  obtain ⟨u,first,t,last,eq⟩ := done
  rw [← eq]
  have flag : (Full.bit d.ok).every label = true := by simp [Full.bit,Full.Value.every,label]
  change t.every label = true
  exact replaceEvery (replaceEvery valid typed first) flag last

#print axioms unpack
#print axioms vectorAt
#print axioms reserveEvery
end Makoto.S1.HostReserve.StaticVec
