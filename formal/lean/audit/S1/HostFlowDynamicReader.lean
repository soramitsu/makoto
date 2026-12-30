import HostFlowDynamicChainRun
import HostSharedRoot

/-! A shared key and an exclusive output go to a reader in slot 6.
    It calls a two-value helper in slot 5 while the loan is open.
    Recover both proofs from the original ordered questions under
    the interpretation of the current observation. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain.Borrowed
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def helper (p : Schema.Program) : Bool :=
  p.fns[5]?.any fun f =>
    (match f.params with | [⟨0,.Value⟩,⟨1,.Value⟩] => true | _ => false) &&
    Calls.declared p f && f.intrinsic.isNone && !f.mayDiverge &&
    (Goal.goals p f).isSome && f.body.any fun code =>
      valueTree code && decide (valueCost code ≤ 12) &&
      match Static.block p f code (Static.begin f) with
      | some ⟨none,[]⟩ => true
      | _ => false

def reader (p : Schema.Program) : Bool :=
  helper p && p.fns[6]?.any fun g =>
    (match g.params with | [⟨0,.Ref⟩,⟨1,.RefMut⟩] => true | _ => false) &&
    ((List.range 2).all fun j => g.locals[j]?.any fun d => decide (d.ty = .Slice (.Int .U8))) &&
    g.intrinsic.isNone && issued p g && g.body.any (Reader.accepts p)

variable {p : Schema.Program} {i : Nat} {t : Packet} {f : Func} {code : Block}

theorem leaf [Meaning] (ordered : Ordered p t) (ok : helper p = true) : Reader.Helper p := by
  simp only [helper,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Option.isSome_iff_exists,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨f,idx,⟨⟨⟨⟨mode,decl⟩,plain⟩,finite⟩,rows,made⟩,code,block,⟨tree,cost⟩,stat⟩ := ok
  have valid := Split.original ordered (fun _ => true) 5 rfl f rows idx (by simp [block]) made
  refine ⟨f,code,rows,idx,decl,plain,?_,finite,block,?_,made,valid,tree,cost⟩
  · split at mode <;> first | assumption | contradiction
  split at stat <;> first | assumption | contradiction

theorem ready [Meaning] (ordered : Ordered p t) (ok : reader p = true) :
    Reader.Helper p ∧ ∃ g body, Reader.Ready p g body := by
  simp only [reader,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,List.mem_range,
    Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  obtain ⟨pair,g,idx,⟨⟨⟨mode,slices⟩,ordinary⟩,yes⟩,body,block,test⟩ := ok
  obtain ⟨_,made,_,valid⟩ := original ordered idx block yes
  refine ⟨leaf ordered pair,g,body,idx,ordinary,?_,slices,block,test,?_⟩
  · split at mode <;> first | assumption | contradiction
  exact fun good pre prep => Wrapper.initialPending made block valid good pre prep

theorem caller (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (selected : selection p [i,6,5] = true) (idx : p.fns[i]? = some f)
    (block : f.body = some code) (test : issued p f = true)
    (ok : reader p = true) (plan : chain p (byCredential 6) code = true) :
    Checked p [i,6,5] i f code (allowance 17 code) := by
  intro m eqs obs agree args good pre input w b depth limit
  letI := m
  obtain ⟨_,made,_,valid⟩ := original (ordered m eqs) idx block test
  obtain ⟨pair,_,_,link⟩ := ready (ordered m eqs) ok
  exact Reader.checks selected (by simp) idx agree plan
    (fun _ prep => Wrapper.initialPending made block valid good pre prep) pair link depth

#print axioms leaf
#print axioms ready
#print axioms caller
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain.Borrowed
