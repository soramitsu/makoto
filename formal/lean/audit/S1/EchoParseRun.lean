import EchoParse
import DataGoalLevel
import DataGoalRule

/-! Check one parser body in its original function slot. Hide other bodies
    and intrinsic labels. Check that the two rows of generated obligations
    are identical. The result is conditional on all of those obligations, including the proof obligations for termination. -/
namespace Makoto.S1.Raw.Full.Goal.EchoParse
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def project (p : Program) (i : Nat) (f : Func) : Program :=
  {p with fns := (p.fns.map fun g => {g with body := none, intrinsic := none}).set i f}

variable {p : Program} {i : Nat} {f : Func} {xs : List Int}

private def rowEntryEq (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

/-- Check syntax, including the sites, binder metadata, and order. Both
    generators must succeed. -/
def sameGoals (p q : Program) (f : Func) : Bool :=
  letI : DecidableEq Obligation := rowEntryEq
  match goals p f, goals q f with
  | some gs, some hs => decide (gs = hs)
  | _,_ => false

def enabled (p : Program) (i : Nat) (f : Func) : Bool :=
  let q := project p i f
  recognized f && Calls.accepts handed q && layered q && wide q && sameGoals p q f

theorem generated {gs : List Obligation} (check : enabled p i f = true) (gen : goals p f = some gs) :
    goals (project p i f) f = some gs := by
  have same := (Bool.and_eq_true_iff.mp check).2
  change sameGoals p (project p i f) f = true at same
  unfold sameGoals at same
  rw [gen] at same
  cases eg : goals (project p i f) f with
  | none => rw [eg] at same; contradiction
  | some hs =>
    rw [eg] at same
    letI : DecidableEq Obligation := rowEntryEq
    exact congrArg some (of_decide_eq_true same).symm

theorem index (atSlot : p.fns[i]? = some f) : (project p i f).fns[i]? = some f := by
  have lt : i < p.fns.length := (List.getElem?_eq_some_iff.mp atSlot).choose
  simp [project,lt]

theorem settled [Meaning] {gs : List Obligation} (gen : goals (project p i f) f = some gs)
    (valid : ∀ o ∈ gs, o.Valid (project p i f)) : Settled (project p i f) := by
  intro j g slot active
  simp only [project,List.getElem?_set,List.length_map,List.getElem?_map] at slot
  split at slot
  · split at slot <;> try contradiction
    cases slot
    exact ⟨gs,gen,valid⟩
  · cases eq : p.fns[j]? <;> simp [eq] at slot
    subst g
    contradiction

theorem byte {v : Int} (bytes : Bytes xs) (atByte : v ∈ xs) : Data.inRange .U8 v = true := by
  obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp atByte
  have lt : j < xs.length := (List.getElem?_eq_some_iff.mp h).choose
  have bounds := bytes j (by omega) (by unfold Makoto.Seq.len; omega)
  simp [Makoto.Seq.get,List.getD,h] at bounds
  change decide (0 ≤ v ∧ v < 256) = true
  exact decide_eq_true (by omega)

theorem admissible (p : Program) (ok : recognized f = true)
    (bytes : Bytes xs) (size : xs.length < 2^64) : Static.Admissible p f [input xs] := by
  obtain ⟨params,_,⟨d,rest,locals,ty⟩,_⟩ := signature ok
  refine ⟨by simp [params],?_,?_,?_⟩
  · rintro (_|k) v l arg decl
    · simp only [locals,List.getElem?_cons_zero,Option.some.injEq] at arg decl
      subst v l
      rw [ty]
      change fits p false (63+1) (.Slice (.Int .U8)) (.node .array _) = true
      rw [fits,Bool.and_eq_true]
      refine ⟨by simpa using size,List.all_eq_true.mpr ?_⟩
      intro n mem
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      change fits p false (62+1) (.Int .U8) (.node (.number y .U8) []) = true
      simp [fits,byte bytes hy]
    · simp at arg
  · simp [input,number,Value.live,Value.every,filled]
  · have emptyOwners (ys : List Int) :
        (ys.map fun x => number x .U8).flatMap Value.owners = [] := by
      induction ys with
      | nil => rfl
      | cons x ys ih => simp only [List.map_cons,List.flatMap_cons,ih]; rw [number,Value.owners]; rfl
    simp [input,Value.owners,Kind.owns,emptyOwners]

theorem requirements [Meaning] (ok : recognized f = true)
    (size : xs.length ≤ most p (.Int .U8)) : Requires p f [input xs] ∧ f.mayDiverge = false := by
  obtain ⟨_,_,⟨d,rest,locals,ty⟩,_⟩ := signature ok
  have clean : f.requires = [] ∧ f.mayDiverge = false := by
    unfold recognized at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at ok
    exact ⟨ok.1.1.1.1.1.1.1.2,ok.1.1.2⟩
  refine ⟨⟨?_,by simp [clean.1]⟩,clean.2⟩
  rintro (_|k) v l t arg decl slice
  · simp only [locals,List.getElem?_cons_zero,Option.some.injEq] at arg decl
    subst v l
    rw [ty] at slice
    cases slice
    simpa [input,Value.children] using size
  · simp at arg

/-- Every typed byte input has a successful execution with the released
    result predicate, for all sufficiently large budgets and fuel. -/
theorem total [m : Meaning] {gs : List Obligation} {code : Block}
    (atSlot : p.fns[i]? = some f) (body : f.body = some code) (check : enabled p i f = true)
    (exactModel : EchoModel.Exact m)
    (gen : goals (project p i f) f = some gs)
    (valid : ∀ o ∈ gs, o.Valid (project p i f))
    (bytes : Bytes xs) (size : xs.length < 2^64) (stream : Calls.Oracle := Calls.noInput) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
        ∃ out o, Calls.enter (project p i f) i [input xs] b fuel stream = .success out ∧
          out.value = output o ∧ Makoto.S1.WindowsValues.returned xs o ∧
          (∀ n, o = some n → Data.inRange .U16 n = true) ∧
          Calls.Ensures (project p i f) i [input xs] b fuel out stream := by
  simp only [enabled,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨ok,accepted⟩,levels⟩,isWide⟩,_⟩ := check
  have bound : xs.length ≤ most (project p i f) (.Int .U8) := by
    rw [most,if_pos isWide]; omega
  obtain ⟨pre,finite⟩ := requirements ok bound
  have pos := index atSlot
  obtain ⟨depth,steps,runs⟩ := totalStack handedLend accepted (settled gen valid) (layeredSound levels)
    pos body finite (admissible _ ok bytes size) pre stream
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,done,post⟩ := runs b deep long fuel enough
  have ensured := Calls.ensured done
  obtain ⟨g,_,_,_,start,_,_,_,_,_,fitsOut,_⟩ := ensured
  obtain ⟨_,eq,_⟩ := start
  rw [pos] at eq
  cases eq
  obtain ⟨o,val,good,range⟩ := returned exactModel ok bytes (Static.fitsHas fitsOut) post
  exact ⟨out,o,done,val,good,range,Calls.ensured done⟩

end Makoto.S1.Raw.Full.Goal.EchoParse
