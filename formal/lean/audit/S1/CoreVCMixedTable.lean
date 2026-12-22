import CoreVCMixedBlock

/-! Check an ordered table of mixed-width scalar bodies. A lower call
decreases the rank, a self-call decreases the entry tuple, and the
intra-procedural proof establishes every nested loop descent separately.
The interpreter consumes no rank, invariants or symbolic path information. -/
namespace Makoto.S1.CoreVC.Calls.Mixed
open Bridge Bridge.Emit Windows
open Rec (eligible value components)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def procedure (ds : Schema.Program) (r : Rank) (i : Nat)
    (f : Schema.Func) (n : Nat) : Option (List Goal) := do
  let b ← body f
  guard (plain f b.ret b.result)
  let p ← params f {} (List.range f.params.length)
  let qs ← b.pre.mapM (emitExpr p.path none)
  let q ← generate ds r i f n b.stmts (p.learn qs)
  let v ← emitExpr q.out.path none b.result
  let last ← posts f b.last q.out.path v 1 b.post
  return q.goals ++ last

def item (ds : Schema.Program) (r : Rank) (n i : Nat) (f : Schema.Func) : Option (List Goal) :=
  if i < 5 then if builtin i f then some [] else none
  else if ds.entry == some i then if unitEntry f then some [] else none
  else if eligible f then procedure ds r i f n else none

def table (ds : Schema.Program) (r : Rank) (n : Nat) : Nat → List Schema.Func → Option (List Goal)
  | _, [] => some []
  | i, f :: fs => return (← item ds r n i f) ++ (← table ds r n (i+1) fs)

def regenerate (ds : Schema.Program) (r : Rank) (n : Nat) : Option (List Goal) :=
  if header ds then table ds r n 0 ds.fns else none

def accepts (ds : Schema.Program) (r : Rank) (n : Nat) (inv : Inventory) : Bool :=
  decide (regenerate ds r n = some inv.goals) && formatted inv

def Complete (ds : Schema.Program) (r : Rank) (n : Nat) :=
  header ds = true ∧ ∀ i f, ds.fns[i]? = some f →
    if i < 5 then builtin i f = true
    else if ds.entry == some i then unitEntry f = true
    else eligible f = true ∧ ∃ goals, procedure ds r i f n = some goals ∧ Valid goals

variable {ds : Schema.Program} {r : Rank} {i n d m : Nat} {run : Runner}
  {f : Schema.Func} {p : Cursor} {s : State} {ρ : Env} {gs : List Goal}
  {inv : Inventory}

theorem accepted_iff :
    accepts ds r n inv = true ↔ regenerate ds r n = some inv.goals ∧ formatted inv = true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]

theorem exact_inventory (ok : accepts ds r n inv = true) :
    inv.rules = 2 ∧ regenerate ds r n = some inv.goals ∧
    inv.statements = inv.goals.map Goal.lines := by
  obtain ⟨raw,matchOut⟩ := accepted_iff.mp ok
  simp only [formatted,Bool.and_eq_true,beq_iff_eq] at matchOut
  exact ⟨matchOut.1.1.1,raw,matchOut.2⟩

private theorem selected {i j : Nat} {fs : List Schema.Func}
    (done : table ds r n i fs = some gs) (valid : Valid gs) (atFn : fs[j]? = some f) :
    ∃ goals, item ds r n (i+j) f = some goals ∧ Valid goals := by
  induction fs generalizing i j gs with
  | nil => contradiction
  | cons g fs ih =>
    simp only [table,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨a,head,b,tail,rfl⟩ := done
    obtain ⟨first,rest⟩ := valid_parts valid
    cases j with
    | zero => cases atFn; exact ⟨_,head,first⟩
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact ih tail rest atFn

theorem complete (done : regenerate ds r n = some gs)
    (valid : Valid gs) : Complete ds r n := by
  have hdr : header ds = true := by
    unfold regenerate at done
    split at done
    · assumption
    · contradiction
  refine ⟨hdr,?_⟩
  intro i fn atFn
  rw [regenerate,if_pos hdr] at done
  obtain ⟨goals,atI,proofs⟩ := selected done valid atFn
  rw [Nat.zero_add,item] at atI
  split
  · rename_i lt
    simp only [if_pos lt] at atI
    split at atI
    · assumption
    · contradiction
  · rename_i ge
    simp only [if_neg ge] at atI
    split
    · rename_i hit
      rw [if_pos hit] at atI
      split at atI
      · assumption
      · contradiction
    · rename_i miss
      rw [if_neg miss] at atI
      split at atI
      · exact ⟨by assumption,_,atI,proofs⟩
      · contradiction

theorem procedure_body (done : procedure ds r i f n = some gs) : ∃ b, body f = some b := by
  rw [procedure] at done
  obtain ⟨b,read,_⟩ := Option.bind_eq_some_iff.mp done
  exact ⟨b,read⟩

theorem procedure_sound {b : Body} {args : List Int}
    (lower : Ready ds r i n f (initial args))
    (done : procedure ds r i f n = some gs) (valid : Valid gs)
    (read : body f = some b) (adm : Admitted f b args) :
    ∃ t x depth, execute (dispatch ds n depth) f depth n b.stmts (initial args) = some t ∧
      Answer f b args t x := by
  rw [procedure] at done
  obtain ⟨b',decoded,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨retOK,done⟩ := guard_ok done
  obtain ⟨start,init,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨reqs,pre,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨q,steps,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨v,result,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨last,post,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  obtain ⟨first,final⟩ := valid_parts valid
  cases Option.some.inj (read.symm.trans decoded)
  obtain ⟨arity,frame,admitted⟩ := adm
  have sc : Scoped ({} : Cursor).path := ⟨by simp,by simp⟩
  have real : Realizes ({} : Cursor).path (initial args) (fun _ => 0) :=
    ⟨trivial,by simp [Holds],by simp⟩
  obtain ⟨scope,ρ,live⟩ := parameters init sc real frame (by
    intro i h
    have hi : i < args.length := arity.symm ▸ List.mem_range.mp h
    exact ⟨args[i],getElem?_pos args i hi⟩)
  obtain ⟨reqScope,interpret⟩ := Loop.expressions scope pre
  have truth := (interpret live).1.mp admitted
  have incoming := extend scope reqScope
  have compiled := block_sound lower n steps
  obtain ⟨t,σ,depth,run,fit,keep,active,_⟩ := compiled.safe incoming first frame (learn live truth) (fun _ _ => rfl)
  have out := compiled.scope incoming
  obtain ⟨sv,get⟩ := source out result
  have ret := get active
  exact ⟨t,v.val σ,depth,run depth n (Nat.le_refl _) (Nat.le_refl _),ret,plain_fit fit retOK ret,
    postconditions out active sv post final,fit,keep⟩

/-- Stack sufficiency is derived from two independent well-founded orders.
Calls between functions decrease their table rank. Self calls must decrease
the mathematical value of an immutable parameter tuple. -/
theorem reaches (all : Complete ds r n) (h : Nat) :
    ∀ {i : Nat} {f : Schema.Func} {b : Body}, r i < h → 5 ≤ i → ds.entry ≠ some i →
      ds.fns[i]? = some f → body f = some b → ∀ args, Admitted f b args →
        ∃ t x d, dispatch ds n d i args = some (t,x) ∧ Answer f b args t x := by
  induction h with
  | zero => intro i f b small; omega
  | succ h lower =>
    intro i f b bound index nonentry pos read args
    have checked := all.2 i f pos
    rw [if_neg (by omega : ¬ i < 5),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at checked
    obtain ⟨_,goals,done,proved⟩ := checked
    have wf := Tuple.wellFounded (fun xs : List Int => value (initial xs)) (components f)
    induction args using wf.induction with
    | h args self =>
      intro adm
      have ready : Ready ds r i n f (initial args) := by
        intro j g c vs less idx ordinaryFn atFn seen ok
        rcases less with lt | ⟨rfl,smaller⟩
        · exact lower (by omega) idx ordinaryFn atFn seen vs ok
        · cases Option.some.inj (pos.symm.trans atFn)
          cases Option.some.inj (read.symm.trans seen)
          exact self vs smaller ok
      obtain ⟨t,x,d,exec,out⟩ := procedure_sound ready done proved read adm
      refine ⟨t,x,d+1,?_,out⟩
      simp [dispatch,pos,read,guard,eligible_of index nonentry adm,exec,out.1]

def Correct (ds : Schema.Program) (n i : Nat) (f : Schema.Func) :=
  ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
    ∃ t x depth, Answer f b args t x ∧ ∀ m d, n ≤ m → depth ≤ d →
      dispatch ds m d i args = some (t,x) ∧ direct ds m d i args = some (t,x)

def Checked (ds : Schema.Program) (n : Nat) :=
  header ds = true ∧ ∀ i f, ds.fns[i]? = some f →
    if i < 5 then builtin i f = true
    else if ds.entry == some i then unitEntry f = true
    else eligible f = true ∧ Correct ds n i f

theorem sound (ok : accepts ds r n inv = true) (valid : Valid inv.goals) :
    Checked ds n := by
  have all := complete (exact_inventory ok).2.1 valid
  refine ⟨all.1,?_⟩
  intro i f pos
  have checked := all.2 i f pos
  by_cases small : i < 5
  · rw [if_pos small] at checked ⊢
    exact checked
  · rw [if_neg small] at checked ⊢
    by_cases entry : (ds.entry == some i) = true
    · rw [if_pos entry] at checked ⊢
      exact checked
    · rw [if_neg entry] at checked ⊢
      obtain ⟨_,done,_⟩ := checked.2
      obtain ⟨b,read⟩ := procedure_body done
      refine ⟨checked.1,b,read,?_⟩
      intro args adm
      obtain ⟨t,x,depth,success,answer⟩ := reaches all (r i + 1)
        (Nat.lt_succ_self _) (Nat.le_of_not_gt small) (fun e => entry (beq_iff_eq.mpr e))
        pos read args adm
      refine ⟨t,x,depth,answer,?_⟩
      intro m d budget stackBudget
      obtain ⟨c,e⟩ := stable ds budget stackBudget
      exact ⟨c success,e success⟩

theorem from_bytes {bytes : Windows.CoreBytes.Bytes}
    (read : Windows.CoreBytes.Projected bytes Schema.decode ds)
    (ok : accepts ds r n inv = true) (valid : Valid inv.goals) :
    ∀ q, Windows.CoreBytes.Projected bytes Schema.decode q → Checked q n := by
  intro q again
  cases read.unique again
  exact sound ok valid

variable {b : Body} {args : List Int}

/-- No evaluation oracle, stack cutoff or preselected outcome appears
in the conclusion. The quantified result includes the complete frame. -/
theorem outcome (good : Checked ds n) (index : 5 ≤ i) (nonentry : ds.entry ≠ some i)
    (pos : ds.fns[i]? = some f) (seen : body f = some b) (adm : Admitted f b args) :
    ∃ t x, Answer f b args t x ∧ ∀ out, Runs ds i args out ↔ out = (t,x) := by
  have h := good.2 i f pos
  rw [if_neg (Nat.not_lt.mpr index),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at h
  obtain ⟨_,other,read,ok⟩ := h
  cases Option.some.inj (seen.symm.trans read)
  obtain ⟨t,x,d,answer,all⟩ := ok args adm
  have run : Runs ds i args (t,x) := ⟨n,d,.inl (all n d (Nat.le_refl _) (Nat.le_refl _)).1⟩
  exact ⟨t,x,answer,fun out => ⟨fun reached => deterministic reached run,fun eq => eq.symm ▸ run⟩⟩

theorem semantic {bytes : CoreBytes.Bytes}
    (read : CoreBytes.Projected bytes Schema.decode ds)
    (ok : accepts ds r n inv = true) (valid : Valid inv.goals)
    {q : Schema.Program} (observed : CoreBytes.Projected bytes Schema.decode q)
    (index : 5 ≤ i) (nonentry : q.entry ≠ some i) (pos : q.fns[i]? = some f)
    (seen : body f = some b) (adm : Admitted f b args) :
    ∃ t x, Answer f b args t x ∧ ∀ out, Runs q i args out ↔ out = (t,x) :=
  outcome (from_bytes read ok valid q observed) index nonentry pos seen adm

#print axioms procedure_sound
#print axioms reaches
#print axioms exact_inventory
#print axioms sound
#print axioms semantic
end Makoto.S1.CoreVC.Calls.Mixed
