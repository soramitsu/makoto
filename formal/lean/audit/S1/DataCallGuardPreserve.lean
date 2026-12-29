import DataCallGuardSlots

/-! Immediate calls have no suspended caller frame. Trace each successful
    heap operation through lending, collecting, restoring and writing the
    result. Console output leaves all slots alone and byte input changes
    only the result slot. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Program} {s : State} {d : Change} {i j l k : Nat} {dst : Option Nat}
    {xs : List Arg} {gs : List Spec} {g : Func} {op : HeapOp}

theorem served (slot : l ∉ dst.toList) (free : l ∉ xs.flatMap claimed)
    (ok : serve p s op g dst k xs gs = .ok d) :
    d.advice = {} ∧ Same l s.live.store d.data.live.store := by
  simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,vs,looks,back,t,given,_,_,ws,dead,v,_,_,_,e,done,rfl⟩ := ok
  simp only [answer,bindOk,mustOk,reqOk,pureOk,Prod.exists] at done
  obtain ⟨_,_,outs,r,got,_,_,w,put,rfl⟩ := done
  simp only [resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
  obtain ⟨u,write,ret⟩ := put
  have away : ∀ q, some q ∈ outs.map Prod.fst → l ≠ q.localId := by
    intro q hit eq
    rw [collectedAt got] at hit
    exact free (eq.symm ▸ targetRoots given hit)
  have same := ((Calls.lent given).1 l free).trans
    ((restoredAt away write).trans (resultAt slot ret))
  exact ⟨rfl,same⟩

theorem immediate (target : p.fns[k]? = some g) (direct : g.body = none)
    (free : l ∉ dst.toList ++ xs.flatMap claimed)
    (ok : reach p s dst k xs gs = .ok d) :
    d.advice = {} ∧ Same l s.live.store d.data.live.store := by
  simp only [List.mem_append,not_or] at free
  simp only [reach,bindOk,mustOk,target,Option.some.injEq] at ok
  obtain ⟨_,rfl,ok⟩ := ok
  split at ok
  · exact served free.1 free.2 ok
  split at ok
  · unfold Calls.emit at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl,.refl⟩
  split at ok
  · simp only [receive,bindOk,mustOk,pureOk] at ok
    obtain ⟨_,put,rfl⟩ := ok
    exact ⟨rfl,resultAt free.1 put⟩
  simp only [call,bindOk,mustOk,reqOk,target,Option.some.injEq] at ok
  obtain ⟨_,rfl,_,valid,_⟩ := ok
  simp [signature,direct] at valid

def keeps (p : Program) (i j : Nat) (dst : Option Nat) (k : Nat) (xs : List Arg) : Bool :=
  let changes := dst.toList ++ xs.flatMap claimed
  (p.fns[k]?).any (fun g => g.body.isNone) && decide (i ∉ changes ∧ j ∉ changes)

theorem carried (active : Distinct s.live.store i j) (stable : keeps p i j dst k xs = true)
    (ok : perform p s (.Call dst (.Fn k) xs gs) = .ok d) :
    invoke p d.advice k false = .next ∧ Distinct d.data.live.store i j := by
  simp only [keeps,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none,
    decide_eq_true_eq] at stable
  obtain ⟨⟨g,target,direct⟩,left,right⟩ := stable
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨_,_,_,_,ran⟩ := ok
  obtain ⟨advice,first⟩ := immediate target direct left ran
  have second := (immediate target direct right ran).2
  obtain ⟨x,y,atX,atY,live⟩ := active
  refine ⟨?_,x,y,first.2.trans atX,second.2.trans atY,live⟩
  simp [invoke,advice,target,direct]

#print axioms served
#print axioms immediate
#print axioms carried
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
