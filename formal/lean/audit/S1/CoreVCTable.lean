import CoreVCBlock

/-! From ordered raw syntax back to all admitted executions of every
procedure. Independent of search, proof receipts and any chosen examples. -/
namespace Makoto.S1.CoreVC
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {f : Schema.Func} {b : Body} {s : State} {p : Cursor} {ρ : Env}
  {gs : List Goal} {n site : Nat} {v : Term}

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

theorem postconditions {qs : List Expr} (sc : Scoped p.path)
    (real : Realizes p.path s ρ) (sv : Within p.path.decls.length v)
    (done : posts f site p.path v n qs = some gs) (valid : Valid gs) :
    TrueAt s (some (v.val ρ)) qs := by
  induction qs generalizing n gs with
  | nil => simp [TrueAt]
  | cons a qs ih =>
    simp only [posts,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨x,head,rest,tail,rfl⟩ := done
    have eq : ∀ t, some v = some t → Within p.path.decls.length t := by
      intro t h
      cases h
      exact sv
    have now := (translated sc eq head).2 (out := some (v.val ρ)) real (by
      intro t h
      cases h
      rfl)
    have truth : x.val ρ = 1 := discharge (valid _ List.mem_cons_self) real
    rw [truth] at now
    intro q m
    rcases List.mem_cons.mp m with rfl | later
    · exact now
    · exact ih tail (fun g h => valid g (List.mem_cons_of_mem _ h)) q later

theorem procedure_sound (done : procedure f n = some gs) (valid : Valid gs) :
    Correct f n := by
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
  have compiled := block_sound f n steps
  obtain ⟨t,σ,run,fit,keep,active,_⟩ := compiled.safe incoming first frame (learn live truth)
  have out := compiled.scope incoming
  obtain ⟨sv,get⟩ := source out result
  have ret := get active
  exact ⟨t,v.val σ,fun m le => ⟨run m le,ret,plain_fit fit retOK ret,
    postconditions out active sv post final,fit,keep⟩⟩

/-- Validate the whole input profile, including sites and dead functions.
Standard print declarations can only occur in the first five positions.
They are never callable in this fragment. -/
def ordinary (f : Schema.Func) : Bool :=
  !f.isPublic && !f.test && !f.inlineAlways && !f.clearRegisters && f.intrinsic.isNone &&
  !f.mayDiverge &&
  f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty &&
  f.effects.isEmpty && !f.name.modName.isEmpty && !f.name.name.isEmpty &&
  f.name.modName != "@builtin" && f.locals.all (fun d => !d.ghost && (scalar d.ty).isSome) &&
  decide (f.locals.map sourceOrigin).Nodup && f.params.zipIdx.all (fun (param,i) =>
    param.localId == i && param.mode == .Value &&
      (f.locals[i]?).any fun d => !d.isMutable && match d.origin with
        | .Source .. => true | .Temp .. => false) &&
  f.body.any fun code =>
    let ids := sourceSites code
    ids == List.range ids.length

def header (prog : Schema.Program) : Bool :=
  prog.types.isEmpty && prog.consts.isEmpty && prog.specFns.isEmpty && prog.lemmas.isEmpty &&
  prog.examples.isEmpty && 5 ≤ prog.fns.length && decide (prog.fns.map fullName).Nodup &&
  prog.entry.all (fun i => 5 ≤ i && i < prog.fns.length)

def item (entry : Option Nat) (n i : Nat) (f : Schema.Func) : Option (List Goal) :=
  if i < 5 then if builtin i f then some [] else none
  else if entry == some i then if unitEntry f then some [] else none
  else if ordinary f then procedure f n else none

def table (entry : Option Nat) (n : Nat) : Nat → List Schema.Func → Option (List Goal)
  | _, [] => some []
  | i, f :: fs => return (← item entry n i f) ++ (← table entry n (i+1) fs)

def regenerate (prog : Schema.Program) (n : Nat) : Option (List Goal) :=
  if header prog then table prog.entry n 0 prog.fns else none

def Checked (prog : Schema.Program) (n : Nat) :=
  header prog = true ∧ ∀ i f, prog.fns[i]? = some f →
    if i < 5 then builtin i f = true
    else if prog.entry == some i then unitEntry f = true
    else ordinary f = true ∧ Correct f n

private theorem selected {entry : Option Nat} {i j : Nat} {fs : List Schema.Func}
    (done : table entry n i fs = some gs) (valid : Valid gs) (atFn : fs[j]? = some f) :
    ∃ goals, item entry n (i+j) f = some goals ∧ Valid goals := by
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

theorem table_sound {prog : Schema.Program} (done : regenerate prog n = some gs)
    (valid : Valid gs) : Checked prog n := by
  have hdr : header prog = true := by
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
      · exact ⟨by assumption,procedure_sound atI proofs⟩
      · contradiction

end Makoto.S1.CoreVC
