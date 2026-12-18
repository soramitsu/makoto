import LocalCTableInitBytes

/-!
The initializer of v4 reads v0 through v3 in any permissible order.
Evaluation order changes the retained event list, not the association
between each expression and its designated array index. The gather
proof applies to any four readable images, including unequal images.
-/
namespace NativeProof.LocalCTableInit
open LocalCFrame (Visible Memory Byte)
open LocalCMove (Readable Writable Public)
open LocalCEvaluation (Tree Policy Files Event Inserts Eval)
open LocalCLookupIO (load publicLoad)
open LocalCGuardLog (effect)

abbrev Values := Fin 4 → List Byte

def slot (i : Fin 4) := 4096 + 24*i.val

def image (m : Memory) : Values := fun i => (effect m (slot i) 24).reads

def packed (fields : Values) := fields 0 ++ fields 1 ++ fields 2 ++ fields 3

def collect (k : Values → Code) : List (Fin 4) → Values → Code
  | [], xs => k xs
  | i :: more, xs => .access (.load (slot i) 24) fun e =>
      collect k more (fun j => if j = i then e.reads else xs j)

def array (order : List (Fin 4)) : Code :=
  collect (fun fields => put 4192 96 (packed fields)) order (fun _ => [])

def loads (m : Memory) (order : List (Fin 4)) :=
  order.map (fun i => Event.access (.load (slot i) 24) (effect m (slot i) 24))

variable {v : Visible} {m u : Memory} {p : Policy} {f : Files}
  {k : Values → Code} {order : List (Fin 4)} {es : List Event}

theorem collectInserts (pub : Public v 4096 96)
    (cont : ∀ xs, Inserts v (k xs) (k xs)) (xs : Values) :
    Inserts v (collect k order xs) (collect k order xs) := by
  induction order generalizing xs with
  | nil => exact cont xs
  | cons i order ih =>
    have here : Public v (slot i) 24 := portion pub
      (by unfold slot; omega) (by unfold slot; omega)
    exact .access (publicLoad here) fun _ => ih _

theorem collected (perm : order.Perm [0,1,2,3])
    (live : ∀ i, Readable m (slot i) 24)
    (last : Eval p (k (image m)) m f () u f es) :
    Eval p (collect k order (fun _ => [])) m f () u f (loads m order ++ es) := by
  have aux (rest : List (Fin 4)) (xs : Values)
      (ready : ∀ i, i ∉ rest → xs i = image m i) :
      Eval p (collect k rest xs) m f () u f (loads m rest ++ es) := by
    induction rest generalizing xs with
    | nil =>
      have eq : xs = image m := funext fun i => ready i (by simp)
      subst xs
      exact last
    | cons i rest ih =>
      obtain ⟨step,same⟩ := load (live i)
      rw [collect,loads,List.map_cons,List.cons_append]
      apply Eval.access step
      rw [same]
      apply ih
      intro j outside
      by_cases h : j = i
      · subst j
        simp [image]
      · rw [if_neg h]
        exact ready _ (by simp [h,outside])
  apply aux
  intro i missing
  exact (missing (perm.mem_iff.mpr (show i ∈ [0,1,2,3] from
    (by decide : ∀ j : Fin 4, j ∈ [0,1,2,3]) i))).elim

theorem slice (zero : Zero m 4096 96) (i : Fin 4) :
    Zero m (slot i) 24 := by
  intro j hj
  rw [slot,Nat.add_assoc]
  exact zero _ (by omega)

theorem aggregate (p : Policy) (perm : order.Perm [0,1,2,3])
    (zero : Zero m 4096 96) (space : Writable m 4192 96) :
    Produced p m (array order) 4192 96 5 := by
  have eq : image m = fun _ => List.replicate 24 0 :=
    funext fun i => zeroReads (slice zero i)
  have bytes : packed (image m) = List.replicate 96 0 := by
    rw [eq]
    rfl
  obtain ⟨out,es,init,done,same,size⟩ := cleared p space
  refine ⟨out,loads m order ++ es,?_,done,same,?_⟩
  · intro f
    unfold array
    apply collected perm (fun i => zeroReadable (slice zero i))
    rw [bytes]
    exact init f
  · rw [List.length_append,size,loads,List.length_map,perm.length_eq]
    rfl

theorem arrayInserts (pub : Public v 4096 96) (dest : Public v 4192 96) :
    Inserts v (array order) (array order) :=
  collectInserts pub (fun xs => putInserts dest (packed xs)) _

run_cmd do
  checkNativeProofAxioms ``collectInserts
  checkNativeProofAxioms ``collected
  checkNativeProofAxioms ``slice
  checkNativeProofAxioms ``aggregate
  checkNativeProofAxioms ``arrayInserts

end NativeProof.LocalCTableInit
