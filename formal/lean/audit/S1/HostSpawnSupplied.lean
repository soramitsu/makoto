import HostSpawnProgress

/-! Actual argument slots for an admitted by-value worker. Every live
    shared argument has a worker grant selected from the parent's list.
    There are no extra initialized slots after the last parameter. -/
namespace Makoto.S1.HostSpawn.Decoded
open Raw.Full.Goal Raw.Full.ThreadQuestions SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4500000

def supplied (o : Schema.Operand) (t : Schema.Ty) (v : Value) (cs : List Handle) :=
  match o with
  | .Move _ => ∃ h ∈ cs, cell v t h = true
  | _ => integer t v = true

variable {p : Schema.Program} {f g : Schema.Func} {q : Snapshot} {a : Request}
    {args : List Schema.Operand} {cs hs : List Handle} {xs : List Value} {σ : Sym}
    {dst child : Nat}

theorem Captures.supplies (h : Captures f hs args xs cs) {i : Nat}
    {o : Schema.Operand} (hit : args[i]? = some o) :
    ∃ v t, xs[i]? = some v ∧ tyOf f o = some t ∧ supplied o t v cs := by
  induction h generalizing i with
  | nil => simp at hit
  | @shared k x t h os vs rest ty _ matchCell _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst o
      exact ⟨x,t,rfl,ty,h,List.mem_cons_self,matchCell⟩
    | succ i =>
      obtain ⟨v,u,slot,sort,s⟩ := ih (i := i) hit
      refine ⟨v,u,slot,sort,?_⟩
      cases o with
      | Move =>
        obtain ⟨b,m,eq⟩ := s
        exact ⟨b,List.mem_cons_of_mem _ m,eq⟩
      | _ => exact s
  | @number opr x t os vs rest ty mode typed _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst o
      refine ⟨x,t,rfl,ty,?_⟩
      cases opr with
      | Move => exact False.elim (mode _ rfl)
      | _ => exact typed
    | succ i => exact ih (i := i) hit

structure Supplied (f g : Schema.Func) (args : List Schema.Operand) (w : Snapshot) : Prop where
  arity : g.params.length = args.length
  empty : ∀ i, g.params.length ≤ i → w.slots i = none
  present : ∀ i param, g.params[i]? = some param →
    param.localId = i ∧ param.mode = .Value ∧
    ∃ d o v, g.locals[i]? = some d ∧ args[i]? = some o ∧ w.slots i = some v ∧
      tyOf f o = some d.ty ∧ supplied o d.ty v w.grants.cells

theorem arguments (h : Prepared f q dst child args a)
    (byVal : byValue p f σ child args = true) :
    ∃ g, p.fns[child]? = some g ∧ zeros g = true ∧ g.mayDiverge = false ∧ g.ret = .Unit ∧
      (args.flatMap operandMoves).Nodup ∧ Supplied f g args (worker a) := by
  cases body : p.fns[child]? with
  | none => simp [byValue,body] at byVal
  | some g =>
    simp [byValue,body] at byVal
    obtain ⟨⟨⟨⟨⟨⟨moves,z⟩,term⟩,ret⟩,_⟩,len⟩,all⟩ := byVal
    obtain ⟨os,xs,_,_,slots,classified⟩ := h.arguments
    refine ⟨g,rfl,z,term,ret,moves,len,?_,?_⟩
    · intro i gone
      exact (slots i).trans (List.getElem?_eq_none (by rw [(counts classified).1,← len];exact gone))
    · intro i param present
      have spec := all param i (List.mem_zipIdx_iff_getElem?.mpr present)
      refine ⟨spec.1.1,spec.1.2,?_⟩
      have someVal := spec.2
      cases localAt : g.locals[i]? with
      | none => simp [localAt] at someVal
      | some d =>
        cases argAt : args[i]? with
        | none => simp [localAt,argAt] at someVal
        | some o =>
          simp only [localAt,argAt,Option.any_some,Bool.and_eq_true,beq_iff_eq] at someVal
          obtain ⟨v,t,slot,ty,grant⟩ := classified.supplies argAt
          cases Option.some.inj (ty.symm.trans someVal.1.1)
          exact ⟨d,o,v,rfl,rfl,(slots i).trans slot,ty,grant⟩

#print axioms arguments
end Makoto.S1.HostSpawn.Decoded
