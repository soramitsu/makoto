import OpenLoansReady
import OpenLoansDecode

/-! Each call transfers its exclusive arguments out of the caller,
returns the values from the corresponding callee positions, and
clears those positions. The caller state after writeback is the
state of the very same S1 call. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {ds : Table} {id root : Nat} {f g : Fn} {old s input t out : State}
    {c : Site} {v : Int} {inv : Inventory} {p : Schema.Program}

def NoAlias (c : Site) :=
  (edits c.args).Pairwise (fun x y => x.1 < y.1 ∧ x.2 ≠ y.2) ∧
    ∀ k i, (k,i) ∈ edits c.args → c.dst ≠ some i ∧
      ∀ j a, c.args[j]? = some a → a.value = .reg i → j = k

def Returned (c : Site) (g : Fn) (s out : State) (v : Int) (t : State) :=
  post g (incoming c.args s) out v ∧
  t = outgoing c.args c.dst s out v ∧
  ∃ drained, Owned.finish c.args c.dst (paused c.args s) out v = some (t,drained) ∧
    (∀ k i, (k,i) ∈ edits c.args → paused c.args s i = none ∧ drained k = none ∧
       t i = out k ∧ (out k).isSome = true) ∧
    (∀ i, c.dst ≠ some i → (∀ k, (k,i) ∉ edits c.args) → t i = s i) ∧
    (∀ i, c.dst = some i → t i = some v)

structure Transfer (ds : Table) (id : Nat) (f : Fn) (old : State) (c : Site) (s : State)
    (g : Fn) : Prop where
  target : ds[c.callee]? = some (.proc g)
  mode : c.dst.isSome = g.returnsWord
  legal : Owned.legal f.mutable g.params c.args c.dst = true
  unique : NoAlias c
  initialized : ∀ a ∈ c.args, Bridge.initialized s a.value = true
  prepare : Owned.prepare c.args s = some (actual s (argsOf c.args),paused c.args s)
  start : incoming c.args s = actual s (argsOf c.args)
  admitted : pre g.base (incoming c.args s)
  terminates : Terminates (program ds) (block c.callee g) (incoming c.args s)
  existsReturn : ∃ out v, Runs ds c.callee g g.body (incoming c.args s) out (.ret v)
  call : ∃ t, Runs ds id f (.atom c.step) s t .next
  exactReturn : ∀ t, Runs ds id f (.atom c.step) s t .next ↔
    ∃ out v, Runs ds c.callee g g.body (incoming c.args s) out (.ret v) ∧
       t = outgoing c.args c.dst s out v
  every : ∀ out v h,
    Run (program ds) (block c.callee g) (incoming c.args s) out (.ret v) h →
    h ∧ Returned c g s out v (outgoing c.args c.dst s out v) ∧
      Frame f old (outgoing c.args c.dst s out v)

theorem exactReturn (target : ds[c.callee]? = some (.proc g))
    (ok : (prepare c.args s).isSome = true) :
    Runs ds id f (.atom c.step) s t .next ↔
    ∃ out v, Runs ds c.callee g g.body (incoming c.args s) out (.ret v) ∧
       t = outgoing c.args c.dst s out v := by
  have pos : (program ds).lookup c.callee = function c.callee g := by simp [program,target]
  unfold Runs
  rw [execute,Site.step,code,enabled]
  constructor
  · rintro ⟨h,ran⟩
    cases ran with
    | no _ reject => cases reject
    | yes _ call =>
      generalize eq : (Flow.next : Flow Int) = result at call
      cases call with
      | cut => contradiction
      | call child =>
        rw [pos] at child
        exact ⟨_,_,⟨_,child⟩,rfl⟩
      | @propagate _ _ x => cases x <;> contradiction
  · rintro ⟨out,v,⟨h,ran⟩,rfl⟩
    exact ⟨h,.yes ok (.call (by rw [pos]; exact ran))⟩

theorem returned (loans : legal f.mutable g.params c.args c.dst = true)
    (init : ∀ a ∈ c.args, initialized s a.value = true)
    (answer : post g (incoming c.args s) out v) :
    Returned c g s out v (outgoing c.args c.dst s out v) := by
  have live := fun k i m => answer.1.live k (edit_ok loans (i := i) m).1
  obtain ⟨start,drained,done,clear⟩ := Owned.transfer loans init live v
  have eq : outgoing c.args c.dst s out v = resume c.args c.dst s out v := by
    simp [outgoing,start,done]
  refine ⟨answer,rfl,drained,?_,?_,?_,?_⟩
  · rw [eq]; exact done
  · intro k i m
    rw [eq]
    exact ⟨(clear k i m).1,(clear k i m).2,writeback_edit loans m,live k i m⟩
  · intro i diff off
    rw [eq]; exact unchanged_edit diff off
  · intro i atI
    rw [eq,atI]; exact Owned.result

theorem transfer (read : decode p = some ds) (m : Matches ds inv) (valid : Valid inv.goals)
    (adm : Admitted ds root input) (stack : Stack ds root input id old)
    (atFn : ds[id]? = some (.proc f)) (path : At ds id f old c s) :
    Ready ds id f old c s ∧ ∃ g, Transfer ds id f old c s g := by
  have hit := ready m valid atFn (entered m valid adm stack) path
  obtain ⟨_,g,target,mode,loans⟩ := linked read atFn (member path)
  have no : NoAlias c := ⟨disjoint loans,fun k i mem =>
    ⟨(edit_ok loans mem).2.2.2,fun _ _ arg eq => exclusive loans mem arg eq⟩⟩
  obtain ⟨⟨entry,held⟩,prepared⟩ := Option.isSome_iff_exists.mp hit.prepared
  obtain ⟨init,rfl,rfl⟩ := (prepare_iff loans).mp prepared
  have start : incoming c.args s = actual s (argsOf c.args) := by simp [incoming,prepared,argsOf]
  have safe := correct m valid
  have pos : (program ds).lookup c.callee = function c.callee g := by simp [program,target]
  have precondition := hit.admitted
  rw [Admitted,pos] at precondition
  obtain ⟨tree,out,v,h,ran,_⟩ := safe.total c.callee _ hit.admitted (total _ _)
  rw [pos] at tree ran
  have child : Runs ds c.callee g g.body (incoming c.args s) out (.ret v) := ⟨h,ran⟩
  refine ⟨hit,g,target,mode,loans,no,init,prepared,start,precondition,tree,⟨out,v,child⟩,
    ⟨_,(exactReturn target hit.prepared).mpr ⟨out,v,child,rfl⟩⟩,
    fun _ => exactReturn target hit.prepared,?_⟩
  intro t w proof run
  have checked := safe.safe c.callee _ hit.admitted
  rw [pos] at checked
  obtain ⟨truth,good⟩ := checked t _ proof run
  obtain ⟨_,eq,post⟩ := good.resolve_left (by simp)
  cases eq
  exact ⟨truth,returned loans init post,hit.preserved _ _ (by rw [pos]; exact post)⟩

#print axioms exactReturn
#print axioms returned
#print axioms transfer
end Makoto.S1.Mutable.OpenLoans
