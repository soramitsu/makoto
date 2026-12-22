import CoreVCCallBlock

/-! Compile a full table, including uncalled functions. A successful check
provides actual executions. It does not require caller-supplied proofs of
callee contracts, termination, or successful return. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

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
  else if ordinary f then procedure ds r i f n else none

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
    else ordinary f = true ∧ ∃ goals, procedure ds r i f n = some goals ∧ Valid goals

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

private theorem preconditions {qs : List Expr} {ts : List Term}
    (sc : Scoped p.path) (real : Realizes p.path s ρ)
    (done : qs.mapM (emitExpr p.path none) = some ts)
    (ok : TrueAt s none qs) :
    (∀ t ∈ ts, Within p.path.decls.length t) ∧ Holds ts ρ := by
  induction qs generalizing ts with
  | nil =>
    cases done
    exact ⟨by simp,by simp [Holds]⟩
  | cons a qs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨v,head,rest,tail,rfl⟩ := done
    obtain ⟨scope,val⟩ := source sc head
    obtain ⟨more,live⟩ := ih tail (fun q h => ok q (List.mem_cons_of_mem _ h))
    have trueV : v.holds ρ := Option.some.inj ((val real).symm.trans (ok a List.mem_cons_self))
    exact ⟨by simpa only [List.forall_mem_cons] using And.intro scope more,
      by simpa only [Holds,List.forall_mem_cons] using And.intro trueV live⟩

theorem procedure_sound (lower : Available ds r i run)
    (done : procedure ds r i f n = some gs) (valid : Valid gs) :
    ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
      ∃ t x, (∀ k, n ≤ k → execute run f k b.stmts (initial args) = some t) ∧
        Answer f b args t x := by
  rw [procedure] at done
  obtain ⟨b,decoded,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨retOK,done⟩ := guard_ok done
  obtain ⟨start,init,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨reqs,pre,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨q,steps,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨v,result,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨last,post,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  obtain ⟨first,final⟩ := valid_parts valid
  refine ⟨b,decoded,?_⟩
  intro args adm
  obtain ⟨arity,frame,admitted⟩ := adm
  have sc : Scoped ({} : Cursor).path := ⟨by simp,by simp⟩
  have real : Realizes ({} : Cursor).path (initial args) (fun _ => 0) :=
    ⟨trivial,by simp [Holds],by simp⟩
  obtain ⟨scope,ρ,live⟩ := parameters init sc real frame (by
    intro i h
    have hi : i < args.length := arity.symm ▸ List.mem_range.mp h
    exact ⟨args[i],getElem?_pos args i hi⟩)
  obtain ⟨reqScope,truth⟩ := preconditions scope live pre admitted
  have incoming := extend scope reqScope
  have compiled := block_sound lower f n steps
  obtain ⟨t,σ,run,fit,keep,active,_⟩ := compiled.safe incoming first frame (learn live truth)
  have out := compiled.scope incoming
  obtain ⟨sv,get⟩ := source out result
  have ret := get active
  exact ⟨t,v.val σ,run,ret,plain_fit fit retOK ret,
    postconditions out active sv post final,fit,keep⟩

theorem checkPre_iff {qs : List Expr} : checkPre s qs = true ↔ TrueAt s none qs := by
  simp [checkPre,TrueAt]

/-- Strong progress at arbitrary stack and block budgets. Forward and
backward edges both use the supplied *checked* rank, never table order. -/
theorem stack (all : Complete ds r n) (budget : n ≤ m) (depth : Nat) :
    ∀ {i : Nat} {f : Schema.Func}, r i < depth → 5 ≤ i → ds.entry ≠ some i →
      ds.fns[i]? = some f → ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
        ∃ t x, dispatch ds m depth i args = some (t,x) ∧ Answer f b args t x := by
  induction depth with
  | zero => intro i f small; omega
  | succ d ih =>
    intro i f short localFn ordinaryFn atFn
    have lower : Available ds r i (dispatch ds m d) := by
      intro j g b args less index nonentry pos read adm
      obtain ⟨other,found,correct⟩ := ih (by omega) index nonentry pos
      cases Option.some.inj (found.symm.trans read)
      exact correct args adm
    have checked := all.2 i f atFn
    rw [if_neg (by omega : ¬ i < 5),if_neg (fun h => ordinaryFn (beq_iff_eq.mp h))] at checked
    obtain ⟨_,goals,done,proved⟩ := checked
    obtain ⟨b,read,proc⟩ := procedure_sound lower done proved
    refine ⟨b,read,?_⟩
    intro args adm
    obtain ⟨t,x,finished,answer⟩ := proc args adm
    refine ⟨t,x,?_,answer⟩
    have pre := checkPre_iff.mpr adm.2.2
    simp [dispatch,atFn,read,adm.1,pre,guard,finished m budget,answer.1]

end Makoto.S1.CoreVC.Calls
