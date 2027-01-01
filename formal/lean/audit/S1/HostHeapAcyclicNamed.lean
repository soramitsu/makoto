import HostHeapAcyclicPackage

/-! An entry with actual backing names can accept nested vectors even when
    its parameter types alone do not imply naming. Combine successful
    completion with the exact ledger for that same execution. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def verifyNamed (bytes : List UInt8) (fid : Nat) (args : List Full.Value)
    (ids : List Nat) (patience depth : Nat) : Option (Schema.Program × Func × Nat) := do
  let (p,f) ← Apart.verify bytes fid ids patience depth
  guard (Residue.inputs p f args && f.ensures.all (Across.sameLength f))
  let code ← f.body
  let n ← cost p depth code
  return (p,f,n)

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {bytes : List UInt8}
    {f : Func} {ids : List Nat} {patience depth n : Nat}
    {obs : Obs} {req : HostBox.Request obs}

private theorem namedFacts {i : Nat} {args : List Full.Value}
    (ok : verifyNamed bytes i args ids patience depth = some (p,f,n)) :
    Apart.verify bytes i ids patience depth = some (p,f) ∧ Residue.inputs p f args = true ∧
    Raw.decodeAll bytes = some p ∧ Bridge.declarations p = true ∧ GateRaw.Drive.bodyless p = true ∧
    p.fns[i]? = some f ∧ (∀ o k, Borrow.Function o p f k) ∧
    Static.Admissible p f args ∧ args.all (Full.Value.every StaticVec.label) = true ∧
    Clauses p f args ∧ ∃ code, f.body = some code ∧ cost p depth code = some n := by
  simp only [verifyNamed,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
  obtain ⟨u,g,checked,_,⟨valid,clauses⟩,code,fn,k,shape,rfl,rfl,rfl⟩ := ok
  refine ⟨checked,valid,?_⟩
  simp only [Apart.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at checked
  obtain ⟨p',read,_,⟨decl,hosts⟩,f',index,_,⟨mem,scan⟩,rfl,rfl⟩ := checked
  simp only [Residue.inputs,Bool.and_eq_true,decide_eq_true_eq,Static.zipAll] at valid
  obtain ⟨⟨⟨⟨count,_,distinct⟩,typed⟩,live⟩,names⟩ := valid
  have good : Static.Admissible p' f' args := ⟨count,typed,List.all_eq_true.mp live,distinct⟩
  exact ⟨read,decl,hosts,index,fun o j => Apart.issued o scan j mem index,
    good,names,contracts good clauses,code,fn,shape⟩

/-- For this entry and argument tree the original goals hold at every positive
    depth with limits permitted, and above the computed bounds without limits. -/
theorem namedGoals {a : VC.Input}
    (ok : verifyNamed bytes a.fid a.args ids patience depth = some (p,f,n))
    (obs : Obs) (pos : 0 < a.budget.depth) :
    let post := VC.Package.promises a.args
    (VC.Package.goals p a obs true post ∧ VC.Bound.verified p a obs true post) ∧
    (n+2 ≤ a.budget.depth → n+1 ≤ a.budget.steps →
      VC.Package.goals p a obs false post ∧ VC.Bound.verified p a obs false post) := by
  obtain ⟨_,_,_,decl,hosts,index,proved,good,names,claims,_,fn,shape⟩ := namedFacts ok
  let test := {a with budget := budget n}
  have goal := generatedNamed (a := test) index fn shape (proved obs _) good names claims rfl
  have rect := VC.Depth.rectangle (a := test) (obs := obs) (post := VC.Package.promises a.args)
    decl hosts (VC.Depth.promises a.args) goal a.budget pos
  exact ⟨⟨VC.Bound.exactCheck.mpr rect.1,rect.1⟩,fun enough time =>
    ⟨VC.Bound.exactCheck.mpr (rect.2 enough time),rect.2 enough time⟩⟩

theorem namedEntry
    (ok : verifyNamed bytes req.fid req.args ids patience depth = some (p,f,n))
    (time : n+1 ≤ req.budget.steps) (space : n+2 ≤ req.budget.depth) (fuel : n+1 ≤ req.fuel) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ out, HostReserve.entry bytes req = .success out ∧
      Raw.Full.Goal.Promises p f req.args out.memory.host.calls.live.store out.value ∧
      let k := Apart.draws req.oracle req.next out.memory.next
      ∃ c t, Raw.beginAt machine p req.fid = some c ∧ Calls.prepare p f req.args = some t ∧
        Raw.Full.Correct machine (HostReserve.engine obs req.oracle) p f req.budget c
          (HostBox.start req f t) out ∧ Static.Has p false f.ret out.value ∧
        req.next ≤ out.memory.next ∧ k + out.memory.stock.length = req.fuel ∧
        out.memory.stock = (HostBox.start req f t).stock.drop k ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 req.args ++ (HostBox.start req f t).stock.take k) := by
  obtain ⟨checked,valid,read,_,_,index,proved,good,names,claims,_,fn,shape⟩ := namedFacts ok
  have ledger := Apart.entry (req := req) checked valid
  obtain ⟨out,run,post⟩ := executesNamed (req := req) index fn shape (proved obs _)
    good names claims time space fuel
  have done : HostReserve.entry bytes req = .success out := by
    simpa only [HostReserve.entry,read] using run
  rw [done] at ledger
  exact ⟨Raw.uniqueAt read,out,done,post,ledger⟩

#print axioms namedGoals
#print axioms namedEntry
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
