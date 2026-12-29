import HostCellConstructorPair

/-! The checker can test a single representative cell number even
    when other scheduled tasks allocate between calls. Only the
    chosen fresh number is installed in a real frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t id : Nat} {r : Pool obs} {d : Request} {x : Wrap}

def renumber (x : Wrap) (i : Nat) : Wrap :=
  {x with cell := {x.cell with id := i}}

theorem reassigned {h : Handle} {ty : Schema.Ty}
    (typed : handle ty (raw h) = some h) (i : Nat) :
    handle ty (raw {h with id := i}) = some {h with id := i} := by
  obtain ⟨_,rfl⟩ := recognized typed
  rcases h with ⟨j,k,t⟩
  cases k
  · rfl
  · simp [handle,carrier,raw] at typed
    subst t
    rfl

theorem sameCaller (j : Site) (i : Nat) :
    caller p b (registered p b q d i) j = caller p b (registered p b q d id) j := by
  by_cases eq : j.dst = d.atSite.dst
  · simp only [caller,registered,hole,store,setSlot,eq,if_true,Option.isNone_some]
    rfl
  · simp only [caller,registered,hole,store,setSlot,if_neg eq]
    rfl

theorem fresh (new : make p b q = some d)
    (pack : wrapper p b (registered p b q d id) = some x)
    (src : x.src = d.atSite.dst) (pos : 0 < i) :
    wrapper p b (registered p b q d i) = some (renumber x i) := by
  have eq := identified (prepared new) (verified pack) src
  simp only [wrapper,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at pack ⊢
  obtain ⟨j,read,f,g,fn,pack⟩ := pack
  refine ⟨j,read,f,g,(sameCaller _ _).trans fn,?_⟩
  split at pack <;> try contradiction
  rename_i a arg
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at pack ⊢
  obtain ⟨decl,atDecl,v,slot,h,typed,_,⟨⟨⟨⟨⟨⟨⟨ne,clear⟩,write⟩,effect⟩,_⟩,blank⟩,dest⟩,matches'⟩,rfl⟩ := pack
  change a = _ at src
  change h = _ at eq
  subst a h
  have real := (prepared new).atSlot id
  have same := Option.some.inj (slot.symm.trans real.1)
  subst v
  exact ⟨decl,atDecl,_,((prepared new).atSlot i).1,_,reassigned typed i,(),
    ⟨⟨⟨⟨⟨⟨⟨ne,clear⟩,write⟩,effect⟩,pos⟩,blank⟩,dest⟩,matches'⟩,rfl⟩

#print axioms fresh
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
