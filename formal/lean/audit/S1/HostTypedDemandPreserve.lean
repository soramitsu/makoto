import HostTypedDemandEdges
import HostTypedDemandVectors

/-! Determine the argument vectors emitted by the two remaining
    recursive bodies. Both use a strictly smaller measure. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}

def front (d : Image) := Image.node .list (slice d.children 0 (d.children.length - 1))

theorem sumEdges (ok : Demands.sum e = true) :
    edges p m v 0 e = some (if (v.cur 0).children.length = 0 then [] else [[front (v.cur 0)]]) := by
  unfold Demands.sum at ok
  split at ok <;> try contradiction
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
  unfold Demands.dropLast at lo hi
  split at lo <;> try contradiction
  split at hi <;> try contradiction
  subst_vars
  have word : isBool p .MathInt = false := rfl
  simp [edges,append,mean,means,Image.yes,meanBinary,word,intOp,numeric,zero,one,front]
  split <;> rfl

theorem ledger (ok : Demands.sum g.body = true) (params : g.params = [0])
    (typesOK : types g = [.Seq (.Int .U64)]) (rt : route g = some .free)
    (ready : Ready p 0 g ds) : Closed p m 0 g ds := by
  obtain ⟨idx,⟨order,typed⟩,_⟩ := ready
  rw [typesOK] at typed
  match ds with
  | [s] =>
    obtain ⟨seq,_⟩ := typed
    have found := sumEdges (p:=p) (m:=m) (v:=.given g [s]) ok
    have root : (View.given g [s]).cur 0 = s := by simp [View.given,params,List.lookup_cons]
    rw [root] at found
    split at found
    · exact stopped found
    rename_i nonempty
    apply step found
    · refine ⟨idx,⟨order,?_⟩,g,.free,idx,rt,trivial⟩
      rw [typesOK]
      exact ⟨shortened seq,trivial⟩
    exact shorterLength nonempty
  | [] | _::_::_ => simp [Fits] at typed

theorem continuationEdge (seq : v.cur 0 = row xs) (index : v.cur 1 = .int x)
    (ok : continuation e = true) : edges p m v 1 e = some [[row (slot xs x),.int (x-1)]] := by
  unfold continuation at ok
  split at ok <;> try contradiction
  unfold offset at ok
  split at ok <;> try contradiction
  subst_vars
  have add (x y : Int) : wordMean .AddWrap .U8 x y = WorkspaceModel.add8 x y := rfl
  simp [edges,append,mean,means,seq,index,one,meanBinary,numeric,intOp,add]
  change WorkspaceModel.write8 (row xs) x = _
  exact writeRow _ _

theorem visitEdges (seq : v.cur 0 = row xs) (index : v.cur 1 = .int x)
    (ok : Demands.visit e = true) :
    edges p m v 1 e = some (if x = 0 then [] else [[row (slot xs x),.int (x-1)]]) := by
  unfold Demands.visit at ok
  split at ok <;> try contradiction
  obtain ⟨call,plus⟩ := Bool.and_eq_true_iff.mp ok
  have recurse := continuationEdge (p:=p) (m:=m) seq index call
  unfold offset at plus
  split at plus <;> try contradiction
  subst_vars
  have word : isBool p .MathInt = false := rfl
  simp [edges,append,mean,Image.yes,meanBinary,word,index,zero,recurse]
  split <;> rfl

theorem workspace (ok : Demands.visit g.body = true)
    (typesOK : types g = [.Seq (.Int .U8),.MathInt]) (rt : route g = some .visit)
    (ready : Ready p 1 g ds) : Closed p m 1 g ds := by
  obtain ⟨idx,⟨order,typed⟩,decl,role,atFn,kind,allowed⟩ := ready
  cases Option.some.inj (atFn.symm.trans idx)
  cases Option.some.inj (kind.symm.trans rt)
  obtain ⟨xs,k,valid,rfl⟩ := allowed
  rw [typesOK] at typed
  obtain ⟨seq,_,_⟩ := typed
  have params := (visiting rt).1
  let v := View.given g [row xs,.int k]
  have root : v.cur 0 = row xs := by simp [v,View.given,params,List.lookup_cons]
  have cursor : v.cur 1 = .int k := by simp [v,View.given,params,List.lookup_cons]
  have found := visitEdges (p:=p) (m:=m) root cursor ok
  split at found
  · exact stopped found
  rename_i nz
  apply step found
  · refine ⟨idx,⟨order,?_⟩,g,.visit,idx,rt,_,_,withinSlot valid nz,rfl⟩
    rw [typesOK]
    exact ⟨replaced seq valid,Fit.math,trivial⟩
  have low := valid.2.1.1
  simp only [rank,Image.numInt]
  omega

#print axioms ledger
#print axioms visitEdges
#print axioms workspace
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
