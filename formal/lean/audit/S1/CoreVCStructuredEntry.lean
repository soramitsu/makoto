import CoreVCMixedEntryReceipt

/-! A unit main participates in the same ordered verification condition
generation as every scalar procedure. Its body can contain conditionals,
checks, calls with requirements, assignments and ranked loops. The
original entry index and body stay in the table throughout the proof. -/
namespace Makoto.S1.CoreVC.Native.Structured
open Bridge Bridge.Emit
open Calls (Rank Answer)
open Calls.Mixed (dispatch direct)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def unit (f : Schema.Func) : Bool :=
  ordinary f && f.name.modName == "main" && f.name.name == "main" &&
    f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty &&
    match f.ret with | .Unit => true | _ => false

def finish (s : Schema.Stmt) : Bool :=
  match s.kind with | .Return none => true | _ => false

def entry (p : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func) : Option (List Goal) := do
  guard (unit f)
  let raw ← f.body
  let last ← raw.getLast?
  guard (finish last)
  let q ← Calls.Mixed.generate p r i f 32 raw.dropLast {}
  return q.goals

def item (p : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func) : Option (List Goal) :=
  if p.entry == some i then entry p r i f else Calls.Mixed.item p r 32 i f

def table (p : Schema.Program) (r : Rank) : Nat → List Schema.Func → Option (List Goal)
  | _, [] => some []
  | i, f :: fs => return (← item p r i f) ++ (← table p r (i+1) fs)

def regenerate (p : Schema.Program) : Option (List Goal) := do
  let i ← p.entry
  guard (header p ∧ 5 ≤ i ∧ i < p.fns.length)
  table p (Mixed.ranks p) 0 p.fns

def Complete (p : Schema.Program) (r : Rank) :=
  ∀ i f, p.fns[i]? = some f → ∃ gs, item p r i f = some gs ∧ Valid gs

variable {p : Schema.Program} {r : Rank} {f : Schema.Func} {i : Nat} {gs : List Goal}

private theorem selected {j : Nat} {fs : List Schema.Func}
    (done : table p r i fs = some gs) (valid : Valid gs) (pos : fs[j]? = some f) :
    ∃ goals, item p r (i+j) f = some goals ∧ Valid goals := by
  induction fs generalizing i j gs with
  | nil => contradiction
  | cons g fs ih =>
    simp only [table,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨a,head,b,tail,rfl⟩ := done
    obtain ⟨first,rest⟩ := valid_parts valid
    cases j with
    | zero => cases pos; exact ⟨_,head,first⟩
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact ih tail rest pos

theorem complete (done : regenerate p = some gs) (valid : Valid gs) :
    header p = true ∧ Complete p (Mixed.ranks p) ∧
      ∃ i f, p.entry = some i ∧ 5 ≤ i ∧ p.fns[i]? = some f := by
  rw [regenerate] at done
  obtain ⟨i,start,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨hdr,lower,bound⟩,gen⟩ := guard_ok done
  refine ⟨hdr,?_,i,p.fns[i],start,lower,getElem?_pos p.fns i bound⟩
  intro j g pos
  simpa only [Nat.zero_add] using selected gen valid pos

theorem numeric (all : Complete p r) (idx : 5 ≤ i) (other : p.entry ≠ some i)
    (pos : p.fns[i]? = some f) :
    ∃ goals, Calls.Mixed.procedure p r i f 32 = some goals ∧ Valid goals := by
  obtain ⟨goals,atI,proved⟩ := all i f pos
  have miss : ¬ (p.entry == some i) = true := fun e => other (beq_iff_eq.mp e)
  rw [item,if_neg miss,Calls.Mixed.item,if_neg (Nat.not_lt.mpr idx),if_neg miss] at atI
  split at atI
  · exact ⟨goals,atI,proved⟩
  · contradiction

/-- Re-establish the two descent orders on the unmodified table.
The entry is never a numeric call target, even inside a private loop. -/
theorem reaches (all : Complete p r) (h : Nat) :
    ∀ {i : Nat} {f : Schema.Func} {b : Body}, r i < h → 5 ≤ i → p.entry ≠ some i →
      p.fns[i]? = some f → body f = some b → ∀ args, Admitted f b args →
        ∃ t x d, dispatch p 32 d i args = some (t,x) ∧ Answer f b args t x := by
  induction h with
  | zero => intro i f b small; omega
  | succ h lower =>
    intro i f b bound index nonentry pos read args
    obtain ⟨goals,done,proved⟩ := numeric all index nonentry pos
    have wf := Tuple.wellFounded (fun xs : List Int => Calls.Rec.value (initial xs))
      (Calls.Rec.components f)
    induction args using wf.induction with
    | h args self =>
      intro adm
      have ready : Calls.Mixed.Ready p r i 32 f (initial args) := by
        intro j g c vs less idx ordinaryFn atFn seen ok
        rcases less with lt | ⟨rfl,smaller⟩
        · exact lower (by omega) idx ordinaryFn atFn seen vs ok
        · cases Option.some.inj (pos.symm.trans atFn)
          cases Option.some.inj (read.symm.trans seen)
          exact self vs smaller ok
      obtain ⟨t,x,d,exec,out⟩ := Calls.Mixed.procedure_sound ready done proved read adm
      refine ⟨t,x,d+1,?_,out⟩
      simp [dispatch,pos,read,guard,Calls.Mixed.eligible_of index nonentry adm,exec,out.1]

theorem procedures (all : Complete p r) : MixedEntry.Procedures p := by
  intro j g idx other pos
  obtain ⟨_,done,_⟩ := numeric all idx other pos
  obtain ⟨b,read⟩ := Calls.Mixed.procedure_body done
  refine ⟨b,read,?_⟩
  intro args adm
  obtain ⟨t,x,d,run,ans⟩ := reaches all (r j + 1) (Nat.lt_succ_self _) idx other pos read args adm
  have seen : Calls.Mixed.Runs p j args (t,x) := ⟨32,d,.inl run⟩
  exact ⟨t,x,d,ans,run,fun _ =>
    ⟨fun other => Calls.Mixed.deterministic other seen,fun eq => eq.symm ▸ seen⟩⟩

def Stable (p : Schema.Program) (f : Schema.Func) (raw : List Schema.Stmt) (d : Nat) (t : State) :=
  ∀ n e, 32 ≤ n → d ≤ e →
    Calls.Mixed.execute (dispatch p n e) f e n raw.dropLast (initial []) = some t ∧
    Calls.Mixed.execute (direct p n e) f e n raw.dropLast (initial []) = some t

theorem unique {raw : List Schema.Stmt} {d : Nat} {t : State}
    (runs : Stable p f raw d t) : ∀ u, MixedEntry.Finishes p f raw u ↔ u = t := by
  intro u
  refine ⟨?_,fun eq => eq.symm ▸ (show MixedEntry.Finishes p f raw t from
    ⟨32,d,.inr (runs _ _ (Nat.le_refl _) (Nat.le_refl _)).2⟩)⟩
  rintro ⟨m,k,h⟩
  have extra := Nat.le_max_right 32 m
  have ticks := Nat.le_max_right d k
  have seen := (runs _ _ (Nat.le_max_left 32 m) (Nat.le_max_left d k)).2
  have same : Calls.Mixed.execute (direct p (max 32 m) (max d k)) f (max d k) (max 32 m)
      raw.dropLast (initial []) = some u :=
    h.elim (Calls.Mixed.execute_extends (Calls.Mixed.stable p extra ticks).2 ticks extra)
      (Calls.Mixed.execute_extends (Calls.Mixed.extends_direct p extra ticks) ticks extra)
  exact Option.some.inj (same.symm.trans seen)

def Correct (p : Schema.Program) : Prop :=
  MixedEntry.Procedures p ∧ header p = true ∧
    ∃ i f raw q t σ d, p.entry = some i ∧ 5 ≤ i ∧ p.fns[i]? = some f ∧
      unit f = true ∧ f.body = some raw ∧ MixedEntry.UnitReturn raw ∧
      Calls.Mixed.generate p (Mixed.ranks p) i f 32 raw.dropLast {} = some q ∧ Valid q.goals ∧
      Scoped q.out.path ∧ Realizes q.out.path t σ ∧ Frame f t ∧ Stable p f raw d t ∧
      ∀ u, MixedEntry.Finishes p f raw u ↔ u = t

theorem sound (done : regenerate p = some gs) (valid : Valid gs) : Correct p := by
  obtain ⟨hdr,all,i,f,start,lower,pos⟩ := complete done valid
  obtain ⟨goals,atI,proved⟩ := all i f pos
  rw [item,if_pos (beq_iff_eq.mpr start),entry] at atI
  obtain ⟨shape,atI⟩ := guard_ok atI
  obtain ⟨raw,read,atI⟩ := Option.bind_eq_some_iff.mp atI
  obtain ⟨last,ending,atI⟩ := Option.bind_eq_some_iff.mp atI
  obtain ⟨ret,atI⟩ := guard_ok atI
  obtain ⟨q,generated,atI⟩ := Option.bind_eq_some_iff.mp atI
  cases atI
  have final : MixedEntry.UnitReturn raw := by
    obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp ending
    refine ⟨last,by rw [eq,List.dropLast_concat],?_⟩
    unfold finish at ret
    split at ret
    · assumption
    · contradiction
  have ready : Calls.Mixed.Ready p (Mixed.ranks p) i 32 f (initial []) := by
    intro j g b vs _ idx other atFn seen ok
    exact reaches all (_ + 1) (Nat.lt_succ_self _) idx other atFn seen vs ok
  have sc : Scoped ({} : Cursor).path := ⟨by simp,by simp⟩
  have real : Realizes ({} : Cursor).path (initial []) (fun _ => 0) :=
    ⟨trivial,by simp [Holds],by simp⟩
  have frame : Frame f (initial []) := by simp [Frame,initial]
  have compiled := Calls.Mixed.block_sound ready 32 generated
  obtain ⟨t,σ,d,run,fit,_,live,_⟩ := compiled.safe sc proved frame real (fun _ _ => rfl)
  have stable : Stable p f raw d t := by
    intro n e budget ticks
    obtain ⟨left,right⟩ := Calls.Mixed.stable p budget ticks
    have base := run d 32 (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨Calls.Mixed.execute_extends left ticks budget base,
      Calls.Mixed.execute_extends right ticks budget base⟩
  exact ⟨procedures all,hdr,i,f,raw,q,t,σ,d,start,lower,pos,shape,read,final,generated,
    proved,compiled.scope sc,live,fit,stable,unique stable⟩

#print axioms complete
#print axioms numeric
#print axioms reaches
#print axioms procedures
#print axioms unique
#print axioms sound
end Makoto.S1.CoreVC.Native.Structured
