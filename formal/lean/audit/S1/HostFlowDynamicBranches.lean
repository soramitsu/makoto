import HostFlowDynamicReader

/-! A root can call either of two bodies, each with its own shared
    views, using the same reader. Choose the larger child allowance
    before observing which call is reached. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain.Borrowed
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

def range (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun g =>
    (match g.params with | [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩] => true | _ => false) &&
    (g.locals[0]?.any fun d => decide (d.ty = .Int .I64)) &&
    (g.locals[1]?.any fun d => decide (d.ty = .Int .U8)) &&
    (g.locals[2]?.any fun d => decide (d.ty = .Slice (.Int .U8))) &&
    g.intrinsic.isNone && issued p g && g.body.any (Shared.plan p (byCredential 6) [2])

def one (p : Schema.Program) : Bool :=
  p.fns[8]?.any fun g =>
    (match g.params with | [⟨0,.Value⟩] => true | _ => false) &&
    (g.locals[0]?.any fun d => decide (d.ty = .Int .U8)) &&
    g.intrinsic.isNone && issued p g && g.body.any (Shared.plan p (byCredential 6) [])

variable {p : Schema.Program} {i : Nat} {t : Packet} {f : Func} {code : Block}

theorem ranged (ok : range p = true) :
    ∃ g body, Shared.RangeTarget p g body ∧ issued p g = true ∧
      Shared.plan p (byCredential 6) [2] body = true := by
  simp only [range,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none,
    decide_eq_true_eq] at ok
  obtain ⟨g,idx,⟨⟨⟨⟨⟨mode,socket⟩,byte⟩,slice⟩,ordinary⟩,yes⟩,body,block,test⟩ := ok
  refine ⟨g,body,⟨idx,ordinary,block,?_,socket,byte,slice⟩,yes,test⟩
  split at mode <;> first | assumption | contradiction

theorem valued (ok : one p = true) :
    ∃ g body, Shared.ValueTarget p g body ∧ issued p g = true ∧
      Shared.plan p (byCredential 6) [] body = true := by
  simp only [one,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none,
    decide_eq_true_eq] at ok
  obtain ⟨g,idx,⟨⟨⟨mode,byte⟩,ordinary⟩,yes⟩,body,block,test⟩ := ok
  refine ⟨g,body,⟨idx,ordinary,block,?_,byte⟩,yes,test⟩
  split at mode <;> first | assumption | contradiction

theorem both (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (selected : selection p [i,8,7,6,5] = true) (idx : p.fns[i]? = some f)
    (block : f.body = some code) (test : issued p f = true) (params : f.params = [])
    (ok : reader p = true) (a : range p = true) (z : one p = true)
    (plan : chain p (byTls 7 8) code = true) :
    ∃ cost, Checked p [i,8,7,6,5] i f code cost := by
  obtain ⟨g,left,seven,lhs,short⟩ := ranged a
  obtain ⟨h,right,eight,rhs,long⟩ := valued z
  let bound := max (allowance 17 left) (allowance 17 right)
  refine ⟨allowance bound code,?_⟩
  intro m eqs obs agree args good pre input w b depth limit
  letI := m
  have full := ordered m eqs
  have nil := List.length_eq_zero_iff.mp (good.count.trans (by rw [params]; rfl))
  subst args
  obtain ⟨_,made,_,valid⟩ := original full idx block test
  obtain ⟨_,l,_,lvalid⟩ := original full seven.fn seven.bodyAt lhs
  obtain ⟨_,r,_,rvalid⟩ := original full eight.fn eight.bodyAt rhs
  obtain ⟨pair,_,_,link⟩ := ready full ok
  apply Shared.rootChecks selected idx agree plan
    (fun _ prep => Wrapper.initialPending made block valid good pre prep)
    seven eight (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  intro H I
  obtain ⟨U,first,start⟩ := Shared.build (H := H) (I := I) (entry := f) (root := ⟨f,[]⟩)
    (Q := Sequence.promises [] p f) selected (by simp) (by simp) seven.fn
    (by simp [seven.params]) agree short (Wrapper.initialPending l seven.bodyAt lvalid)
    pair link depth
  obtain ⟨V,second,begin⟩ := Shared.build (H := H) (I := I) (entry := f) (root := ⟨f,[]⟩)
    (Q := Sequence.promises [] p f) selected (by simp) (by simp) eight.fn
    (by simp [eight.params]) agree long (Wrapper.initialPending r eight.bodyAt rvalid)
    pair link depth
  exact ⟨U,V,first,second,start,begin⟩

def route (p : Schema.Program) (f : Func) (code : Block) : List Nat → Bool
  | [6,5] => Ceiling.scan p 96 2 code && chain p (byCredential 6) code
  | [8,7,6,5] => Ceiling.scan p 96 3 code && f.params.isEmpty &&
    range p && one p && chain p (byTls 7 8) code
  | _ => false

def inspect (p : Schema.Program) (i : Nat) (rest : List Nat) : Bool :=
  selection p (i::rest) && HostQuestions.Fixed.closedTable p && reader p &&
    p.fns[i]?.any fun f => EchoReserve.contracts f && issued p f &&
    f.body.any fun code => route p f code rest

theorem uniform [m : Meaning] {rest : List Nat} (law : Raw.Full.Goal.Follows p m)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : inspect p i rest = true) : EchoReserve.Uniform p i := by
  simp only [inspect,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨selected,closed⟩,link⟩,f,idx,⟨independent,test⟩,code,block,check⟩ := ok
  unfold route at check
  split at check <;> try contradiction
  · obtain ⟨scan,plan⟩ := Bool.and_eq_true_iff.mp check
    exact checkedUniform law selected closed idx independent block scan
      (caller ordered selected idx block test link plan)
  simp only [Bool.and_eq_true,List.isEmpty_iff] at check
  obtain ⟨⟨⟨⟨scan,params⟩,left⟩,right⟩,plan⟩ := check
  obtain ⟨_,proof⟩ := both ordered selected idx block test params link left right plan
  exact checkedUniform law selected closed idx independent block scan proof

#print axioms both
#print axioms uniform
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain.Borrowed
