import CoreVCLoopSound

/-! Cover the complete procedure table and connect the observed inventory
to the interpreter at every admitted entry and sufficiently large budget. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def procedure (f : Schema.Func) (n : Nat) : Option (List Goal) := do
  let b ← body f
  guard (plain f b.ret b.result)
  let p ← params f {} (List.range f.params.length)
  let qs ← b.pre.mapM (emitExpr p.path none)
  let code ← b.stmts.mapM (parse f)
  let q ← compile f n code (p.learn qs)
  let v ← emitExpr q.out.path none b.result
  let last ← posts f b.last q.out.path v 1 b.post
  return q.goals ++ last

def item (ds : Schema.Program) (n i : Nat) (f : Schema.Func) : Option (List Goal) :=
  if i < 5 then if builtin i f then some [] else none
  else if ds.entry == some i then if unitEntry f then some [] else none
  else if ordinary f then procedure f n else none

def table (ds : Schema.Program) (n : Nat) : Nat → List Schema.Func → Option (List Goal)
  | _, [] => some []
  | i, f :: fs => return (← item ds n i f) ++ (← table ds n (i+1) fs)

def regenerate (ds : Schema.Program) (n : Nat) : Option (List Goal) :=
  if header ds then table ds n 0 ds.fns else none

def accepts (ds : Schema.Program) (n : Nat) (inv : Inventory) : Bool :=
  decide (regenerate ds n = some inv.goals) && formatted inv

def Complete (ds : Schema.Program) (n : Nat) :=
  header ds = true ∧ ∀ i f, ds.fns[i]? = some f →
    if i < 5 then builtin i f = true
    else if ds.entry == some i then unitEntry f = true
    else ordinary f = true ∧ ∃ goals, procedure f n = some goals ∧ Valid goals

variable {ds : Schema.Program} {i n : Nat}
  {f : Schema.Func} {p : Cursor} {s : State} {ρ : Env} {gs : List Goal}
  {inv : Inventory}

theorem accepted_iff :
    accepts ds n inv = true ↔ regenerate ds n = some inv.goals ∧ formatted inv = true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]

theorem exact_inventory (ok : accepts ds n inv = true) :
    inv.rules = 2 ∧ regenerate ds n = some inv.goals ∧
    inv.statements = inv.goals.map Goal.lines := by
  obtain ⟨raw,matchOut⟩ := accepted_iff.mp ok
  simp only [formatted,Bool.and_eq_true,beq_iff_eq] at matchOut
  exact ⟨matchOut.1.1.1,raw,matchOut.2⟩

private theorem selected {i j : Nat} {fs : List Schema.Func}
    (done : table ds n i fs = some gs) (valid : Valid gs) (atFn : fs[j]? = some f) :
    ∃ goals, item ds n (i+j) f = some goals ∧ Valid goals := by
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

theorem complete (done : regenerate ds n = some gs)
    (valid : Valid gs) : Complete ds n := by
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


def Returns (f : Schema.Func) (b : Body) (code : List Segment) (args : List Int)
    (s : State) (v : Int) (m d : Nat) :=
  run f m d code (initial args) = some s ∧ eval s none b.result = some v ∧
  b.ret.fits v ∧ TrueAt s (some v) b.post ∧ Frame f s ∧ Preserves f (initial args) s

def Correct (f : Schema.Func) (n : Nat) :=
  ∃ b code, body f = some b ∧ b.stmts.mapM (parse f) = some code ∧
    ∀ args, Admitted f b args →
      ∃ t x ticks, ∀ m d, n ≤ m → ticks ≤ d → Returns f b code args t x m d

def Checked (ds : Schema.Program) (n : Nat) :=
  header ds = true ∧ ∀ i f, ds.fns[i]? = some f →
    if i < 5 then builtin i f = true
    else if ds.entry == some i then unitEntry f = true
    else ordinary f = true ∧ Correct f n

theorem procedure_sound (done : procedure f n = some gs) (valid : Valid gs) :
    Correct f n := by
  rw [procedure] at done
  obtain ⟨b,decoded,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨retOK,done⟩ := guard_ok done
  obtain ⟨start,init,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨reqs,pre,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨code,parsed,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨q,steps,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨v,result,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨last,post,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  obtain ⟨first,final⟩ := valid_parts valid
  refine ⟨b,code,decoded,parsed,?_⟩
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
  have compiled := program_sound steps
  obtain ⟨t,σ,ticks,exec,fit,keep,active⟩ := compiled.safe incoming first frame (learn live truth)
  have out := compiled.scope incoming
  obtain ⟨sv,get⟩ := source out result
  have ret := get active
  exact ⟨t,v.val σ,ticks,fun m d le enough => ⟨exec m d le enough,ret,plain_fit fit retOK ret,
    postconditions out active sv post final,fit,keep⟩⟩

theorem sound (ok : accepts ds n inv = true) (valid : Valid inv.goals) : Checked ds n := by
  have all := complete (exact_inventory ok).2.1 valid
  refine ⟨all.1,?_⟩
  intro i f pos
  have h := all.2 i f pos
  by_cases small : i < 5
  · rw [if_pos small] at h ⊢
    exact h
  · rw [if_neg small] at h ⊢
    by_cases entry : (ds.entry == some i) = true
    · rw [if_pos entry] at h ⊢
      exact h
    · rw [if_neg entry] at h ⊢
      obtain ⟨ordinary,_,done,proved⟩ := h
      exact ⟨ordinary,procedure_sound done proved⟩

theorem from_bytes {bytes : Windows.CoreBytes.Bytes}
    (read : Windows.CoreBytes.Projected bytes Schema.decode ds)
    (ok : accepts ds n inv = true) (valid : Valid inv.goals) :
    ∀ q, Windows.CoreBytes.Projected bytes Schema.decode q → Checked q n := by
  intro q again
  cases read.unique again
  exact sound ok valid

#print axioms from_bytes
end Makoto.S1.CoreVC.Loop
